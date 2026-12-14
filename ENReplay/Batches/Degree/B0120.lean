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
namespace EN.Certificate.ReplayDegreeRows.Rows07680

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03104 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1992643) 67108864, degreeTerms% "03104 1;03105 -1;09157 -1;12880 -1;13008 -1;14496 -1;11118 -1;14687 -1;14723 -1;15132 -1;11246 -1;14832 -1;14873 -1;15203 -1;11789 -1;15457 -1;15486 -1;15637 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03105 B07680.0;09157 B07680.1;12880 B07680.2;13008 B07680.3;14496 B07680.4;11118 B07680.5;14687 B07680.6;14723 B07680.7;15132 B07680.8;11246 B07680.9;14832 B07680.10;14873 B07680.11;15203 B07680.12;11789 B07680.13;15457 B07680.14;15486 B07680.15;15637 B07680.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06655 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-53383) 33554432, degreeTerms% "06655 1;06661 -1;16616 -1;17391 -1;18736 -1;19802 -1;18746 -1;19810 -1;23076 -1;23421 -1;22365 -1;24412 -1;26316 -1;27196 -1;26346 -1;27208 -1;30668 -1;31195 -1;25246 -1;25489 -1;28786 -1;29503 -1;28796 -1;29514 -1;31550 -1;31939 -1;32379 -1;32910 -1;33596 -1;34117 -1;33607 -1;34129 -1;34429 -1;34569 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06661 B07680.17;16616 B07680.18;17391 B07680.19;18736 B07680.20;19802 B07680.21;18746 B07680.22;19810 B07680.23;23076 B07680.24;23421 B07680.25;22365 B07680.26;24412 B07680.27;26316 B07680.28;27196 B07680.29;26346 B07680.30;27208 B07680.31;30668 B07680.32;31195 B07680.33;25246 B07680.34;25489 B07680.35;28786 B07680.36;29503 B07680.37;28796 B07680.38;29514 B07680.39;31550 B07680.40;31939 B07680.41;32379 B07680.42;32910 B07680.43;33596 B07680.44;34117 B07680.45;33607 B07680.46;34129 B07680.47;34429 B07680.48;34569 B07680.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06655 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-792697) 67108864, degreeTerms% "06655 1;06660 -1;17236 -1;17391 -1;19605 -1;19802 -1;19615 -1;19810 -1;23328 -1;23421 -1;24333 -1;24412 -1;27052 -1;27196 -1;27073 -1;27208 -1;31150 -1;31195 -1;25428 -1;25489 -1;29347 -1;29503 -1;29358 -1;29514 -1;31898 -1;31939 -1;32852 -1;32910 -1;34026 -1;34117 -1;34038 -1;34129 -1;34497 -1;34569 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06660 B07680.17;17236 B07680.50;17391 B07680.19;19605 B07680.51;19802 B07680.21;19615 B07680.52;19810 B07680.23;23328 B07680.53;23421 B07680.25;24333 B07680.54;24412 B07680.27;27052 B07680.55;27196 B07680.29;27073 B07680.56;27208 B07680.31;31150 B07680.57;31195 B07680.33;25428 B07680.58;25489 B07680.35;29347 B07680.59;29503 B07680.37;29358 B07680.60;29514 B07680.39;31898 B07680.61;31939 B07680.41;32852 B07680.62;32910 B07680.43;34026 B07680.63;34117 B07680.45;34038 B07680.64;34129 B07680.47;34497 B07680.65;34569 B07680.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06655 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2943) 67108864, degreeTerms% "06655 1;06659 -1;18467 -1;18736 -1;19605 -1;19802 -1;22809 -1;23076 -1;23328 -1;23421 -1;26106 -1;26316 -1;27052 -1;27196 -1;30631 -1;30668 -1;31150 -1;31195 -1;28654 -1;28786 -1;29347 -1;29503 -1;31516 -1;31550 -1;31898 -1;31939 -1;33518 -1;33596 -1;34026 -1;34117 -1;34391 -1;34429 -1;34497 -1;34569 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06659 B07680.17;18467 B07680.66;18736 B07680.20;19605 B07680.51;19802 B07680.21;22809 B07680.67;23076 B07680.24;23328 B07680.53;23421 B07680.25;26106 B07680.68;26316 B07680.28;27052 B07680.55;27196 B07680.29;30631 B07680.69;30668 B07680.32;31150 B07680.57;31195 B07680.33;28654 B07680.70;28786 B07680.36;29347 B07680.59;29503 B07680.37;31516 B07680.71;31550 B07680.40;31898 B07680.61;31939 B07680.41;33518 B07680.72;33596 B07680.44;34026 B07680.63;34117 B07680.45;34391 B07680.73;34429 B07680.48;34497 B07680.65;34569 B07680.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06655 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (85981) 4194304, degreeTerms% "06655 1;06658 -1;18476 -1;18746 -1;19615 -1;19810 -1;22809 -1;23076 -1;23328 -1;23421 -1;26125 -1;26346 -1;27073 -1;27208 -1;30631 -1;30668 -1;31150 -1;31195 -1;28664 -1;28796 -1;29358 -1;29514 -1;31516 -1;31550 -1;31898 -1;31939 -1;33529 -1;33607 -1;34038 -1;34129 -1;34391 -1;34429 -1;34497 -1;34569 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06658 B07680.17;18476 B07680.74;18746 B07680.22;19615 B07680.52;19810 B07680.23;22809 B07680.67;23076 B07680.24;23328 B07680.53;23421 B07680.25;26125 B07680.75;26346 B07680.30;27073 B07680.56;27208 B07680.31;30631 B07680.69;30668 B07680.32;31150 B07680.57;31195 B07680.33;28664 B07680.76;28796 B07680.38;29358 B07680.60;29514 B07680.39;31516 B07680.71;31550 B07680.40;31898 B07680.61;31939 B07680.41;33529 B07680.77;33607 B07680.46;34038 B07680.64;34129 B07680.47;34391 B07680.73;34429 B07680.48;34497 B07680.65;34569 B07680.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06655 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-475329) 67108864, degreeTerms% "06655 1;06657 -1;21934 -1;22365 -1;24333 -1;24412 -1;26106 -1;26316 -1;27052 -1;27196 -1;26125 -1;26346 -1;27073 -1;27208 -1;30631 -1;30668 -1;31150 -1;31195 -1;32331 -1;32379 -1;32852 -1;32910 -1;33518 -1;33596 -1;34026 -1;34117 -1;33529 -1;33607 -1;34038 -1;34129 -1;34391 -1;34429 -1;34497 -1;34569 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06657 B07680.17;21934 B07680.78;22365 B07680.26;24333 B07680.54;24412 B07680.27;26106 B07680.68;26316 B07680.28;27052 B07680.55;27196 B07680.29;26125 B07680.75;26346 B07680.30;27073 B07680.56;27208 B07680.31;30631 B07680.69;30668 B07680.32;31150 B07680.57;31195 B07680.33;32331 B07680.79;32379 B07680.42;32852 B07680.62;32910 B07680.43;33518 B07680.72;33596 B07680.44;34026 B07680.63;34117 B07680.45;33529 B07680.77;33607 B07680.46;34038 B07680.64;34129 B07680.47;34391 B07680.73;34429 B07680.48;34497 B07680.65;34569 B07680.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06655 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-212087) 67108864, degreeTerms% "06655 1;06656 -1;25062 -1;25246 -1;25428 -1;25489 -1;28654 -1;28786 -1;29347 -1;29503 -1;28664 -1;28796 -1;29358 -1;29514 -1;31516 -1;31550 -1;31898 -1;31939 -1;32331 -1;32379 -1;32852 -1;32910 -1;33518 -1;33596 -1;34026 -1;34117 -1;33529 -1;33607 -1;34038 -1;34129 -1;34391 -1;34429 -1;34497 -1;34569 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06656 B07680.17;25062 B07680.80;25246 B07680.34;25428 B07680.58;25489 B07680.35;28654 B07680.70;28786 B07680.36;29347 B07680.59;29503 B07680.37;28664 B07680.76;28796 B07680.38;29358 B07680.60;29514 B07680.39;31516 B07680.71;31550 B07680.40;31898 B07680.61;31939 B07680.41;32331 B07680.79;32379 B07680.42;32852 B07680.62;32910 B07680.43;33518 B07680.72;33596 B07680.44;34026 B07680.63;34117 B07680.45;33529 B07680.77;33607 B07680.46;34038 B07680.64;34129 B07680.47;34391 B07680.73;34429 B07680.48;34497 B07680.65;34569 B07680.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03121 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1197329) 33554432, degreeTerms% "03121 1;03125 -1;06667 -1;08077 -1;10424 -2;11493 -2;13838 -1;14338 -1;12886 -1;14506 -1;14708 -2;15151 -2;15463 -1;15643 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03125 B07680.0;06667 B07680.17;08077 B07680.81;10424 B07680.82;11493 B07680.83;10424 B07680.84;11493 B07680.85;13838 B07680.86;14338 B07680.87;12886 B07680.2;14506 B07680.4;14708 B07680.88;15151 B07680.8;14708 B07680.10;15151 B07680.89;15463 B07680.90;15643 B07680.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03121 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1929175) 67108864, degreeTerms% "03121 1;03124 -1;06777 -1;08077 -1;10646 -2;11493 -2;13976 -1;14338 -1;13014 -1;14506 -1;14776 -2;15151 -2;15492 -1;15643 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03124 B07680.0;06777 B07680.91;08077 B07680.81;10646 B07680.92;11493 B07680.83;10646 B07680.93;11493 B07680.85;13976 B07680.94;14338 B07680.87;13014 B07680.3;14506 B07680.4;14776 B07680.7;15151 B07680.8;14776 B07680.95;15151 B07680.89;15492 B07680.15;15643 B07680.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03121 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1216633) 67108864, degreeTerms% "03121 1;03123 -1;08369 -1;10424 -1;10646 -1;11493 -1;11018 -1;13838 -1;13976 -1;14338 -1;11159 -1;14708 -1;14776 -1;15151 -1;11801 -1;15463 -1;15492 -1;15643 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03123 B07680.96;08369 B07680.97;10424 B07680.82;10646 B07680.92;11493 B07680.83;11018 B07680.98;13838 B07680.86;13976 B07680.94;14338 B07680.87;11159 B07680.5;14708 B07680.88;14776 B07680.7;15151 B07680.8;11801 B07680.13;15463 B07680.90;15492 B07680.15;15643 B07680.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1216633) 67108864, degreeTerms% "03121 1;03123 -1;08369 -1;10424 -1;10646 -1;11493 -1;11018 -1;13838 -1;13976 -1;14338 -1;11159 -1;14708 -1;14776 -1;15151 -1;11801 -1;15463 -1;15492 -1;15643 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03121 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1764719) 67108864, degreeTerms% "03121 1;03122 -1;09170 -1;12886 -1;13014 -1;14506 -1;11159 -2;14708 -2;14776 -2;15151 -2;11801 -1;15463 -1;15492 -1;15643 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03122 B07680.0;09170 B07680.1;12886 B07680.2;13014 B07680.3;14506 B07680.4;11159 B07680.5;14708 B07680.88;14776 B07680.7;15151 B07680.8;11159 B07680.9;14708 B07680.10;14776 B07680.95;15151 B07680.89;11801 B07680.13;15463 B07680.90;15492 B07680.15;15643 B07680.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06662 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1841029) 33554432, degreeTerms% "06662 1;06667 -1;16617 -1;17392 -1;18737 -2;19803 -2;23077 -1;23422 -1;22366 -1;24414 -1;26319 -2;27199 -2;30669 -1;31196 -1;25247 -1;25490 -1;28787 -2;29504 -2;31551 -1;31940 -1;32380 -1;32911 -1;33597 -2;34118 -2;34430 -1;34570 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06667 B07680.17;16617 B07680.18;17392 B07680.19;18737 B07680.20;19803 B07680.21;18737 B07680.22;19803 B07680.23;23077 B07680.24;23422 B07680.25;22366 B07680.26;24414 B07680.27;26319 B07680.28;27199 B07680.29;26319 B07680.30;27199 B07680.99;30669 B07680.32;31196 B07680.33;25247 B07680.34;25490 B07680.35;28787 B07680.36;29504 B07680.37;28787 B07680.38;29504 B07680.39;31551 B07680.40;31940 B07680.41;32380 B07680.42;32911 B07680.43;33597 B07680.44;34118 B07680.45;33597 B07680.46;34118 B07680.47;34430 B07680.48;34570 B07680.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06662 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1327709) 16777216, degreeTerms% "06662 1;06666 -1;17237 -1;17392 -1;19606 -2;19803 -2;23329 -1;23422 -1;24334 -1;24414 -1;27054 -2;27199 -2;31151 -1;31196 -1;25429 -1;25490 -1;29348 -2;29504 -2;31899 -1;31940 -1;32853 -1;32911 -1;34027 -2;34118 -2;34498 -1;34570 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06666 B07680.17;17237 B07680.50;17392 B07680.19;19606 B07680.51;19803 B07680.21;19606 B07680.52;19803 B07680.23;23329 B07680.53;23422 B07680.25;24334 B07680.54;24414 B07680.27;27054 B07680.55;27199 B07680.29;27054 B07680.56;27199 B07680.99;31151 B07680.57;31196 B07680.33;25429 B07680.58;25490 B07680.35;29348 B07680.59;29504 B07680.37;29348 B07680.60;29504 B07680.39;31899 B07680.61;31940 B07680.41;32853 B07680.62;32911 B07680.43;34027 B07680.63;34118 B07680.45;34027 B07680.64;34118 B07680.47;34498 B07680.65;34570 B07680.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06662 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1340059) 67108864, degreeTerms% "06662 1;06665 -1;18468 -1;18737 -1;19606 -1;19803 -1;22810 -1;23077 -1;23329 -1;23422 -1;26108 -1;26319 -1;27054 -1;27199 -1;30632 -1;30669 -1;31151 -1;31196 -1;28655 -1;28787 -1;29348 -1;29504 -1;31517 -1;31551 -1;31899 -1;31940 -1;33519 -1;33597 -1;34027 -1;34118 -1;34392 -1;34430 -1;34498 -1;34570 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06665 B07680.100;18468 B07680.66;18737 B07680.20;19606 B07680.51;19803 B07680.21;22810 B07680.67;23077 B07680.24;23329 B07680.53;23422 B07680.25;26108 B07680.68;26319 B07680.28;27054 B07680.55;27199 B07680.29;30632 B07680.69;30669 B07680.32;31151 B07680.57;31196 B07680.33;28655 B07680.70;28787 B07680.36;29348 B07680.59;29504 B07680.37;31517 B07680.71;31551 B07680.40;31899 B07680.61;31940 B07680.41;33519 B07680.72;33597 B07680.44;34027 B07680.63;34118 B07680.45;34392 B07680.73;34430 B07680.48;34498 B07680.65;34570 B07680.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1340059) 67108864, degreeTerms% "06662 1;06665 -1;18468 -1;18737 -1;19606 -1;19803 -1;22810 -1;23077 -1;23329 -1;23422 -1;26108 -1;26319 -1;27054 -1;27199 -1;30632 -1;30669 -1;31151 -1;31196 -1;28655 -1;28787 -1;29348 -1;29504 -1;31517 -1;31551 -1;31899 -1;31940 -1;33519 -1;33597 -1;34027 -1;34118 -1;34392 -1;34430 -1;34498 -1;34570 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows07680
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07696

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06662 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-8454095) 67108864, degreeTerms% "06662 1;06664 -1;21935 -1;22366 -1;24334 -1;24414 -1;26108 -2;26319 -2;27054 -2;27199 -2;30632 -1;30669 -1;31151 -1;31196 -1;32332 -1;32380 -1;32853 -1;32911 -1;33519 -2;33597 -2;34027 -2;34118 -2;34392 -1;34430 -1;34498 -1;34570 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06664 B07680.17;21935 B07680.78;22366 B07680.26;24334 B07680.54;24414 B07680.27;26108 B07680.68;26319 B07680.28;27054 B07680.55;27199 B07680.29;26108 B07680.75;26319 B07680.30;27054 B07680.56;27199 B07680.99;30632 B07680.69;30669 B07680.32;31151 B07680.57;31196 B07680.33;32332 B07680.79;32380 B07680.42;32853 B07680.62;32911 B07680.43;33519 B07680.72;33597 B07680.44;34027 B07680.63;34118 B07680.45;33519 B07680.77;33597 B07680.46;34027 B07680.64;34118 B07680.47;34392 B07680.73;34430 B07680.48;34498 B07680.65;34570 B07680.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06662 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1535287) 33554432, degreeTerms% "06662 1;06663 -1;25063 -1;25247 -1;25429 -1;25490 -1;28655 -2;28787 -2;29348 -2;29504 -2;31517 -1;31551 -1;31899 -1;31940 -1;32332 -1;32380 -1;32853 -1;32911 -1;33519 -2;33597 -2;34027 -2;34118 -2;34392 -1;34430 -1;34498 -1;34570 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06663 B07680.17;25063 B07680.80;25247 B07680.34;25429 B07680.58;25490 B07680.35;28655 B07680.70;28787 B07680.36;29348 B07680.59;29504 B07680.37;28655 B07680.76;28787 B07680.38;29348 B07680.60;29504 B07680.39;31517 B07680.71;31551 B07680.40;31899 B07680.61;31940 B07680.41;32332 B07680.79;32380 B07680.42;32853 B07680.62;32911 B07680.43;33519 B07680.72;33597 B07680.44;34027 B07680.63;34118 B07680.45;33519 B07680.77;33597 B07680.46;34027 B07680.64;34118 B07680.47;34392 B07680.73;34430 B07680.48;34498 B07680.65;34570 B07680.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03141 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2733685) 67108864, degreeTerms% "03141 1;03146 -1;06674 -1;08084 -1;10431 -1;11499 -1;10487 -1;11544 -1;13852 -1;14344 -1;12842 -1;14501 -1;14694 -1;15144 -1;14740 -1;15208 -1;15470 -1;15650 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03146 B07680.0;06674 B07680.17;08084 B07680.81;10431 B07680.82;11499 B07680.83;10487 B07680.84;11544 B07680.85;13852 B07680.86;14344 B07680.87;12842 B07680.2;14501 B07680.101;14694 B07680.88;15144 B07680.8;14740 B07680.10;15208 B07680.89;15470 B07680.90;15650 B07680.16"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03141 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-490569) 16777216, degreeTerms% "03141 1;03145 -1;06784 -1;08084 -1;10653 -1;11499 -1;10716 -1;11544 -1;13983 -1;14344 -1;12976 -1;14501 -1;14762 -1;15144 -1;14866 -1;15208 -1;15501 -1;15650 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03145 B07680.0;06784 B07680.91;08084 B07680.81;10653 B07680.92;11499 B07680.83;10716 B07680.93;11544 B07680.85;13983 B07680.94;14344 B07680.87;12976 B07680.3;14501 B07680.101;14762 B07680.7;15144 B07680.8;14866 B07680.11;15208 B07680.89;15501 B07680.15;15650 B07680.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03141 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-673697) 16777216, degreeTerms% "03141 1;03144 -1;08376 -1;10431 -1;10653 -1;11499 -1;11036 -1;13852 -1;13983 -1;14344 -1;11138 -1;14694 -1;14762 -1;15144 -1;11811 -1;15470 -1;15501 -1;15650 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03144 B07680.0;08376 B07680.97;10431 B07680.82;10653 B07680.92;11499 B07680.83;11036 B07680.98;13852 B07680.86;13983 B07680.94;14344 B07680.87;11138 B07680.5;14694 B07680.88;14762 B07680.7;15144 B07680.8;11811 B07680.13;15470 B07680.90;15501 B07680.15;15650 B07680.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03141 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1764239) 67108864, degreeTerms% "03141 1;03143 -1;08450 -1;10487 -1;10716 -1;11544 -1;11036 -1;13852 -1;13983 -1;14344 -1;11219 -1;14740 -1;14866 -1;15208 -1;11811 -1;15470 -1;15501 -1;15650 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03143 B07680.0;08450 B07680.102;10487 B07680.84;10716 B07680.93;11544 B07680.85;11036 B07680.98;13852 B07680.86;13983 B07680.94;14344 B07680.87;11219 B07680.9;14740 B07680.10;14866 B07680.11;15208 B07680.89;11811 B07680.13;15470 B07680.90;15501 B07680.15;15650 B07680.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03141 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-425951) 33554432, degreeTerms% "03141 1;03142 -1;09114 -1;12842 -1;12976 -1;14501 -1;11138 -1;14694 -1;14762 -1;15144 -1;11219 -1;14740 -1;14866 -1;15208 -1;11811 -1;15470 -1;15501 -1;15650 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03142 B07680.0;09114 B07680.1;12842 B07680.2;12976 B07680.3;14501 B07680.101;11138 B07680.5;14694 B07680.88;14762 B07680.7;15144 B07680.8;11219 B07680.9;14740 B07680.10;14866 B07680.11;15208 B07680.89;11811 B07680.13;15470 B07680.90;15501 B07680.15;15650 B07680.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06668 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1808081) 67108864, degreeTerms% "06668 1;06674 -1;16618 -1;17393 -1;18738 -1;19804 -1;18747 -1;19812 -1;23079 -1;23423 -1;22358 -1;24413 -1;26317 -1;27198 -1;26329 -1;27209 -1;30670 -1;31197 -1;25248 -1;25492 -1;28789 -1;29506 -1;28798 -1;29516 -1;31552 -1;31941 -1;32381 -1;32912 -1;33598 -1;34119 -1;33608 -1;34130 -1;34431 -1;34571 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06674 B07680.17;16618 B07680.18;17393 B07680.19;18738 B07680.20;19804 B07680.21;18747 B07680.22;19812 B07680.23;23079 B07680.24;23423 B07680.25;22358 B07680.26;24413 B07680.103;26317 B07680.28;27198 B07680.29;26329 B07680.30;27209 B07680.99;30670 B07680.32;31197 B07680.33;25248 B07680.34;25492 B07680.35;28789 B07680.36;29506 B07680.37;28798 B07680.38;29516 B07680.39;31552 B07680.40;31941 B07680.41;32381 B07680.42;32912 B07680.43;33598 B07680.44;34119 B07680.45;33608 B07680.46;34130 B07680.47;34431 B07680.48;34571 B07680.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06668 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-513543) 8388608, degreeTerms% "06668 1;06673 -1;17238 -1;17393 -1;19607 -1;19804 -1;19616 -1;19812 -1;23330 -1;23423 -1;24326 -1;24413 -1;27053 -1;27198 -1;27064 -1;27209 -1;31152 -1;31197 -1;25431 -1;25492 -1;29350 -1;29506 -1;29360 -1;29516 -1;31900 -1;31941 -1;32854 -1;32912 -1;34028 -1;34119 -1;34039 -1;34130 -1;34499 -1;34571 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06673 B07680.17;17238 B07680.50;17393 B07680.19;19607 B07680.51;19804 B07680.21;19616 B07680.52;19812 B07680.23;23330 B07680.53;23423 B07680.25;24326 B07680.54;24413 B07680.103;27053 B07680.55;27198 B07680.29;27064 B07680.56;27209 B07680.99;31152 B07680.57;31197 B07680.33;25431 B07680.58;25492 B07680.35;29350 B07680.59;29506 B07680.37;29360 B07680.60;29516 B07680.39;31900 B07680.104;31941 B07680.41;32854 B07680.62;32912 B07680.43;34028 B07680.63;34119 B07680.45;34039 B07680.64;34130 B07680.47;34499 B07680.65;34571 B07680.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06668 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-536353) 33554432, degreeTerms% "06668 1;06672 -1;18469 -1;18738 -1;19607 -1;19804 -1;22811 -1;23079 -1;23330 -1;23423 -1;26107 -1;26317 -1;27053 -1;27198 -1;30633 -1;30670 -1;31152 -1;31197 -1;28657 -1;28789 -1;29350 -1;29506 -1;31518 -1;31552 -1;31900 -1;31941 -1;33520 -1;33598 -1;34028 -1;34119 -1;34393 -1;34431 -1;34499 -1;34571 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06672 B07680.17;18469 B07680.66;18738 B07680.20;19607 B07680.51;19804 B07680.21;22811 B07680.67;23079 B07680.24;23330 B07680.53;23423 B07680.25;26107 B07680.68;26317 B07680.28;27053 B07680.55;27198 B07680.29;30633 B07680.69;30670 B07680.32;31152 B07680.57;31197 B07680.33;28657 B07680.70;28789 B07680.36;29350 B07680.59;29506 B07680.37;31518 B07680.105;31552 B07680.40;31900 B07680.104;31941 B07680.41;33520 B07680.72;33598 B07680.44;34028 B07680.63;34119 B07680.45;34393 B07680.73;34431 B07680.48;34499 B07680.65;34571 B07680.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06668 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2198803) 67108864, degreeTerms% "06668 1;06671 -1;18477 -1;18747 -1;19616 -1;19812 -1;22811 -1;23079 -1;23330 -1;23423 -1;26117 -1;26329 -1;27064 -1;27209 -1;30633 -1;30670 -1;31152 -1;31197 -1;28666 -1;28798 -1;29360 -1;29516 -1;31518 -1;31552 -1;31900 -1;31941 -1;33530 -1;33608 -1;34039 -1;34130 -1;34393 -1;34431 -1;34499 -1;34571 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06671 B07680.17;18477 B07680.74;18747 B07680.22;19616 B07680.52;19812 B07680.23;22811 B07680.67;23079 B07680.24;23330 B07680.53;23423 B07680.25;26117 B07680.75;26329 B07680.30;27064 B07680.56;27209 B07680.99;30633 B07680.69;30670 B07680.32;31152 B07680.57;31197 B07680.33;28666 B07680.76;28798 B07680.38;29360 B07680.60;29516 B07680.39;31518 B07680.105;31552 B07680.40;31900 B07680.104;31941 B07680.41;33530 B07680.77;33608 B07680.46;34039 B07680.64;34130 B07680.47;34393 B07680.73;34431 B07680.48;34499 B07680.65;34571 B07680.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06668 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-4910825) 67108864, degreeTerms% "06668 1;06670 -1;21928 -1;22358 -1;24326 -1;24413 -1;26107 -1;26317 -1;27053 -1;27198 -1;26117 -1;26329 -1;27064 -1;27209 -1;30633 -1;30670 -1;31152 -1;31197 -1;32333 -1;32381 -1;32854 -1;32912 -1;33520 -1;33598 -1;34028 -1;34119 -1;33530 -1;33608 -1;34039 -1;34130 -1;34393 -1;34431 -1;34499 -1;34571 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06670 B07680.17;21928 B07680.78;22358 B07680.26;24326 B07680.54;24413 B07680.103;26107 B07680.68;26317 B07680.28;27053 B07680.55;27198 B07680.29;26117 B07680.75;26329 B07680.30;27064 B07680.56;27209 B07680.99;30633 B07680.69;30670 B07680.32;31152 B07680.57;31197 B07680.33;32333 B07680.79;32381 B07680.42;32854 B07680.62;32912 B07680.43;33520 B07680.72;33598 B07680.44;34028 B07680.63;34119 B07680.45;33530 B07680.77;33608 B07680.46;34039 B07680.64;34130 B07680.47;34393 B07680.73;34431 B07680.48;34499 B07680.65;34571 B07680.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06668 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-418415) 8388608, degreeTerms% "06668 1;06669 -1;25064 -1;25248 -1;25431 -1;25492 -1;28657 -1;28789 -1;29350 -1;29506 -1;28666 -1;28798 -1;29360 -1;29516 -1;31518 -1;31552 -1;31900 -1;31941 -1;32333 -1;32381 -1;32854 -1;32912 -1;33520 -1;33598 -1;34028 -1;34119 -1;33530 -1;33608 -1;34039 -1;34130 -1;34393 -1;34431 -1;34499 -1;34571 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06669 B07680.17;25064 B07680.80;25248 B07680.34;25431 B07680.58;25492 B07680.35;28657 B07680.70;28789 B07680.36;29350 B07680.59;29506 B07680.37;28666 B07680.76;28798 B07680.38;29360 B07680.60;29516 B07680.39;31518 B07680.105;31552 B07680.40;31900 B07680.104;31941 B07680.41;32333 B07680.79;32381 B07680.42;32854 B07680.62;32912 B07680.43;33520 B07680.72;33598 B07680.44;34028 B07680.63;34119 B07680.45;33530 B07680.77;33608 B07680.46;34039 B07680.64;34130 B07680.47;34393 B07680.73;34431 B07680.48;34499 B07680.65;34571 B07680.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06675 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (25587) 33554432, degreeTerms% "06675 1;06681 -1;16619 -1;17394 -1;18740 -1;19805 -1;18749 -1;19813 -1;23080 -1;23424 -1;22368 -1;24415 -1;26320 -1;27200 -1;26347 -1;27210 -1;30671 -1;31198 -1;25239 -1;25491 -1;28788 -1;29505 -1;28797 -1;29515 -1;31553 -1;31942 -1;32382 -1;32913 -1;33599 -1;34120 -1;33609 -1;34131 -1;34432 -1;34572 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06681 B07680.17;16619 B07680.18;17394 B07680.19;18740 B07680.20;19805 B07680.21;18749 B07680.22;19813 B07680.23;23080 B07680.24;23424 B07680.25;22368 B07680.26;24415 B07680.27;26320 B07680.28;27200 B07680.29;26347 B07680.30;27210 B07680.31;30671 B07680.32;31198 B07680.33;25239 B07680.34;25491 B07680.35;28788 B07680.36;29505 B07680.37;28797 B07680.38;29515 B07680.39;31553 B07680.40;31942 B07680.41;32382 B07680.42;32913 B07680.43;33599 B07680.44;34120 B07680.45;33609 B07680.46;34131 B07680.47;34432 B07680.48;34572 B07680.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06675 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (48529) 8388608, degreeTerms% "06675 1;06680 -1;17239 -1;17394 -1;19608 -1;19805 -1;19617 -1;19813 -1;23331 -1;23424 -1;24335 -1;24415 -1;27055 -1;27200 -1;27074 -1;27210 -1;31153 -1;31198 -1;25430 -1;25491 -1;29349 -1;29505 -1;29359 -1;29515 -1;31900 -1;31942 -1;32855 -1;32913 -1;34029 -1;34120 -1;34040 -1;34131 -1;34500 -1;34572 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06680 B07680.17;17239 B07680.50;17394 B07680.19;19608 B07680.51;19805 B07680.21;19617 B07680.52;19813 B07680.23;23331 B07680.53;23424 B07680.25;24335 B07680.54;24415 B07680.27;27055 B07680.55;27200 B07680.29;27074 B07680.56;27210 B07680.31;31153 B07680.57;31198 B07680.33;25430 B07680.58;25491 B07680.35;29349 B07680.59;29505 B07680.37;29359 B07680.60;29515 B07680.39;31900 B07680.61;31942 B07680.41;32855 B07680.62;32913 B07680.43;34029 B07680.63;34120 B07680.45;34040 B07680.64;34131 B07680.47;34500 B07680.65;34572 B07680.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06675 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (2122559) 67108864, degreeTerms% "06675 1;06679 -1;18470 -1;18740 -1;19608 -1;19805 -1;22812 -1;23080 -1;23331 -1;23424 -1;26109 -1;26320 -1;27055 -1;27200 -1;30634 -1;30671 -1;31153 -1;31198 -1;28656 -1;28788 -1;29349 -1;29505 -1;31518 -1;31553 -1;31900 -1;31942 -1;33521 -1;33599 -1;34029 -1;34120 -1;34394 -1;34432 -1;34500 -1;34572 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06679 B07680.17;18470 B07680.66;18740 B07680.20;19608 B07680.51;19805 B07680.21;22812 B07680.67;23080 B07680.24;23331 B07680.53;23424 B07680.25;26109 B07680.68;26320 B07680.28;27055 B07680.55;27200 B07680.29;30634 B07680.69;30671 B07680.32;31153 B07680.57;31198 B07680.33;28656 B07680.70;28788 B07680.36;29349 B07680.59;29505 B07680.37;31518 B07680.71;31553 B07680.40;31900 B07680.61;31942 B07680.41;33521 B07680.72;33599 B07680.44;34029 B07680.63;34120 B07680.45;34394 B07680.73;34432 B07680.48;34500 B07680.65;34572 B07680.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07696
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07712

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06675 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (110265) 33554432, degreeTerms% "06675 1;06678 -1;18478 -1;18749 -1;19617 -1;19813 -1;22812 -1;23080 -1;23331 -1;23424 -1;26126 -1;26347 -1;27074 -1;27210 -1;30634 -1;30671 -1;31153 -1;31198 -1;28665 -1;28797 -1;29359 -1;29515 -1;31518 -1;31553 -1;31900 -1;31942 -1;33531 -1;33609 -1;34040 -1;34131 -1;34394 -1;34432 -1;34500 -1;34572 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06678 B07680.17;18478 B07680.74;18749 B07680.22;19617 B07680.52;19813 B07680.23;22812 B07680.67;23080 B07680.24;23331 B07680.53;23424 B07680.25;26126 B07680.75;26347 B07680.30;27074 B07680.56;27210 B07680.31;30634 B07680.69;30671 B07680.32;31153 B07680.57;31198 B07680.33;28665 B07680.76;28797 B07680.38;29359 B07680.60;29515 B07680.39;31518 B07680.71;31553 B07680.40;31900 B07680.61;31942 B07680.41;33531 B07680.77;33609 B07680.46;34040 B07680.64;34131 B07680.47;34394 B07680.73;34432 B07680.48;34500 B07680.65;34572 B07680.49"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06675 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (340925) 67108864, degreeTerms% "06675 1;06677 -1;21936 -1;22368 -1;24335 -1;24415 -1;26109 -1;26320 -1;27055 -1;27200 -1;26126 -1;26347 -1;27074 -1;27210 -1;30634 -1;30671 -1;31153 -1;31198 -1;32334 -1;32382 -1;32855 -1;32913 -1;33521 -1;33599 -1;34029 -1;34120 -1;33531 -1;33609 -1;34040 -1;34131 -1;34394 -1;34432 -1;34500 -1;34572 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06677 B07680.17;21936 B07680.78;22368 B07680.26;24335 B07680.54;24415 B07680.27;26109 B07680.68;26320 B07680.28;27055 B07680.55;27200 B07680.29;26126 B07680.75;26347 B07680.30;27074 B07680.56;27210 B07680.31;30634 B07680.69;30671 B07680.32;31153 B07680.57;31198 B07680.33;32334 B07680.79;32382 B07680.42;32855 B07680.62;32913 B07680.43;33521 B07680.72;33599 B07680.44;34029 B07680.63;34120 B07680.45;33531 B07680.77;33609 B07680.46;34040 B07680.64;34131 B07680.47;34394 B07680.73;34432 B07680.48;34500 B07680.65;34572 B07680.49"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06675 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (1005767) 33554432, degreeTerms% "06675 1;06676 -1;25056 -1;25239 -1;25430 -1;25491 -1;28656 -1;28788 -1;29349 -1;29505 -1;28665 -1;28797 -1;29359 -1;29515 -1;31518 -1;31553 -1;31900 -1;31942 -1;32334 -1;32382 -1;32855 -1;32913 -1;33521 -1;33599 -1;34029 -1;34120 -1;33531 -1;33609 -1;34040 -1;34131 -1;34394 -1;34432 -1;34500 -1;34572 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06676 B07680.17;25056 B07680.80;25239 B07680.34;25430 B07680.58;25491 B07680.35;28656 B07680.70;28788 B07680.36;29349 B07680.59;29505 B07680.37;28665 B07680.76;28797 B07680.38;29359 B07680.60;29515 B07680.39;31518 B07680.71;31553 B07680.40;31900 B07680.61;31942 B07680.41;32334 B07680.79;32382 B07680.42;32855 B07680.62;32913 B07680.43;33521 B07680.72;33599 B07680.44;34029 B07680.63;34120 B07680.45;33531 B07680.77;33609 B07680.46;34040 B07680.64;34131 B07680.47;34394 B07680.73;34432 B07680.48;34500 B07680.65;34572 B07680.49"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03157 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-703763) 67108864, degreeTerms% "03157 1;03161 -1;06688 -1;08089 -1;10445 -1;11504 -1;10522 -1;11550 -1;13859 -1;14349 -1;12914 -1;14511 -1;14693 -1;15157 -1;14850 -1;15214 -1;15467 -1;15656 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03161 B07680.0;06688 B07680.91;08089 B07680.81;10445 B07680.92;11504 B07680.83;10522 B07680.93;11550 B07680.85;13859 B07680.94;14349 B07680.87;12914 B07680.3;14511 B07680.4;14693 B07680.7;15157 B07680.8;14850 B07680.11;15214 B07680.12;15467 B07680.15;15656 B07680.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03157 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-735973) 67108864, degreeTerms% "03157 1;03162 -1;06687 -1;08089 -1;10443 -1;11504 -1;10520 -1;11550 -1;13858 -1;14349 -1;12912 -1;14511 -1;14691 -1;15157 -1;14848 -1;15214 -1;15465 -1;15656 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03162 B07680.0;06687 B07680.17;08089 B07680.81;10443 B07680.82;11504 B07680.83;10520 B07680.84;11550 B07680.85;13858 B07680.86;14349 B07680.87;12912 B07680.2;14511 B07680.4;14691 B07680.6;15157 B07680.8;14848 B07680.10;15214 B07680.12;15465 B07680.14;15656 B07680.16"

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
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03157 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-250379) 16777216, degreeTerms% "03157 1;03160 -1;08348 -1;10445 -1;10443 -1;11504 -1;11004 -1;13859 -1;13858 -1;14349 -1;11124 -1;14693 -1;14691 -1;15157 -1;11795 -1;15467 -1;15465 -1;15656 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03160 B07680.0;08348 B07680.97;10443 B07680.82;10445 B07680.92;11504 B07680.83;11004 B07680.98;13858 B07680.86;13859 B07680.94;14349 B07680.87;11124 B07680.5;14691 B07680.6;14693 B07680.7;15157 B07680.8;11795 B07680.13;15465 B07680.14;15467 B07680.15;15656 B07680.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03157 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1162339) 67108864, degreeTerms% "03157 1;03159 -1;08456 -1;10522 -1;10520 -1;11550 -1;11004 -1;13859 -1;13858 -1;14349 -1;11252 -1;14850 -1;14848 -1;15214 -1;11795 -1;15467 -1;15465 -1;15656 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03159 B07680.0;08456 B07680.102;10520 B07680.84;10522 B07680.93;11550 B07680.85;11004 B07680.98;13858 B07680.86;13859 B07680.94;14349 B07680.87;11252 B07680.9;14848 B07680.10;14850 B07680.11;15214 B07680.12;11795 B07680.13;15465 B07680.14;15467 B07680.15;15656 B07680.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03157 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-911167) 67108864, degreeTerms% "03157 1;03158 -1;09163 -1;12914 -1;12912 -1;14511 -1;11124 -1;14693 -1;14691 -1;15157 -1;11252 -1;14850 -1;14848 -1;15214 -1;11795 -1;15467 -1;15465 -1;15656 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03158 B07680.0;09163 B07680.1;12912 B07680.2;12914 B07680.3;14511 B07680.4;11124 B07680.5;14691 B07680.6;14693 B07680.7;15157 B07680.8;11252 B07680.9;14848 B07680.10;14850 B07680.11;15214 B07680.12;11795 B07680.13;15465 B07680.14;15467 B07680.15;15656 B07680.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06682 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (578619) 33554432, degreeTerms% "06682 1;06688 -1;16620 -1;17395 -1;18741 -1;19806 -1;18753 -1;19815 -1;23081 -1;23425 -1;22371 -1;24416 -1;26321 -1;27201 -1;26352 -1;27213 -1;30675 -1;31203 -1;25249 -1;25494 -1;28790 -1;29508 -1;28800 -1;29519 -1;31557 -1;31947 -1;32385 -1;32917 -1;33603 -1;34125 -1;33614 -1;34137 -1;34437 -1;34573 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06688 B07680.17;16620 B07680.18;17395 B07680.19;18741 B07680.20;19806 B07680.21;18753 B07680.22;19815 B07680.23;23081 B07680.24;23425 B07680.25;22371 B07680.26;24416 B07680.27;26321 B07680.28;27201 B07680.29;26352 B07680.30;27213 B07680.31;30675 B07680.32;31203 B07680.33;25249 B07680.34;25494 B07680.35;28790 B07680.36;29508 B07680.37;28800 B07680.38;29519 B07680.39;31557 B07680.40;31947 B07680.41;32385 B07680.42;32917 B07680.43;33603 B07680.44;34125 B07680.45;33614 B07680.46;34137 B07680.47;34437 B07680.48;34573 B07680.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06682 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3234329) 67108864, degreeTerms% "06682 1;06687 -1;17240 -1;17395 -1;19609 -1;19806 -1;19619 -1;19815 -1;23332 -1;23425 -1;24337 -1;24416 -1;27056 -1;27201 -1;27078 -1;27213 -1;31155 -1;31203 -1;25433 -1;25494 -1;29352 -1;29508 -1;29363 -1;29519 -1;31902 -1;31947 -1;32859 -1;32917 -1;34034 -1;34125 -1;34046 -1;34137 -1;34501 -1;34573 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06687 B07680.17;17240 B07680.50;17395 B07680.19;19609 B07680.51;19806 B07680.21;19619 B07680.52;19815 B07680.23;23332 B07680.53;23425 B07680.25;24337 B07680.54;24416 B07680.27;27056 B07680.55;27201 B07680.29;27078 B07680.56;27213 B07680.31;31155 B07680.57;31203 B07680.33;25433 B07680.58;25494 B07680.35;29352 B07680.59;29508 B07680.37;29363 B07680.60;29519 B07680.39;31902 B07680.61;31947 B07680.41;32859 B07680.62;32917 B07680.43;34034 B07680.63;34125 B07680.45;34046 B07680.64;34137 B07680.47;34501 B07680.65;34573 B07680.49"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06682 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-12667) 16777216, degreeTerms% "06682 1;06686 -1;18471 -1;18741 -1;19609 -1;19806 -1;22813 -1;23081 -1;23332 -1;23425 -1;26110 -1;26321 -1;27056 -1;27201 -1;30635 -1;30675 -1;31155 -1;31203 -1;28658 -1;28790 -1;29352 -1;29508 -1;31519 -1;31557 -1;31902 -1;31947 -1;33525 -1;33603 -1;34034 -1;34125 -1;34399 -1;34437 -1;34501 -1;34573 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06686 B07680.17;18471 B07680.66;18741 B07680.20;19609 B07680.51;19806 B07680.21;22813 B07680.67;23081 B07680.24;23332 B07680.53;23425 B07680.25;26110 B07680.68;26321 B07680.28;27056 B07680.55;27201 B07680.29;30635 B07680.69;30675 B07680.32;31155 B07680.57;31203 B07680.33;28658 B07680.70;28790 B07680.36;29352 B07680.59;29508 B07680.37;31519 B07680.71;31557 B07680.40;31902 B07680.61;31947 B07680.41;33525 B07680.72;33603 B07680.44;34034 B07680.63;34125 B07680.45;34399 B07680.73;34437 B07680.48;34501 B07680.65;34573 B07680.49"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06682 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-865857) 67108864, degreeTerms% "06682 1;06685 -1;18482 -1;18753 -1;19619 -1;19815 -1;22813 -1;23081 -1;23332 -1;23425 -1;26131 -1;26352 -1;27078 -1;27213 -1;30635 -1;30675 -1;31155 -1;31203 -1;28668 -1;28800 -1;29363 -1;29519 -1;31519 -1;31557 -1;31902 -1;31947 -1;33536 -1;33614 -1;34046 -1;34137 -1;34399 -1;34437 -1;34501 -1;34573 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06685 B07680.17;18482 B07680.74;18753 B07680.22;19619 B07680.52;19815 B07680.23;22813 B07680.67;23081 B07680.24;23332 B07680.53;23425 B07680.25;26131 B07680.75;26352 B07680.30;27078 B07680.56;27213 B07680.31;30635 B07680.69;30675 B07680.32;31155 B07680.57;31203 B07680.33;28668 B07680.76;28800 B07680.38;29363 B07680.60;29519 B07680.39;31519 B07680.71;31557 B07680.40;31902 B07680.61;31947 B07680.41;33536 B07680.77;33614 B07680.46;34046 B07680.64;34137 B07680.47;34399 B07680.73;34437 B07680.48;34501 B07680.65;34573 B07680.49"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06682 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-768355) 67108864, degreeTerms% "06682 1;06684 -1;21939 -1;22371 -1;24337 -1;24416 -1;26110 -1;26321 -1;27056 -1;27201 -1;26131 -1;26352 -1;27078 -1;27213 -1;30635 -1;30675 -1;31155 -1;31203 -1;32337 -1;32385 -1;32859 -1;32917 -1;33525 -1;33603 -1;34034 -1;34125 -1;33536 -1;33614 -1;34046 -1;34137 -1;34399 -1;34437 -1;34501 -1;34573 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06684 B07680.17;21939 B07680.78;22371 B07680.26;24337 B07680.54;24416 B07680.27;26110 B07680.68;26321 B07680.28;27056 B07680.55;27201 B07680.29;26131 B07680.75;26352 B07680.30;27078 B07680.56;27213 B07680.31;30635 B07680.69;30675 B07680.32;31155 B07680.57;31203 B07680.33;32337 B07680.79;32385 B07680.42;32859 B07680.62;32917 B07680.43;33525 B07680.72;33603 B07680.44;34034 B07680.63;34125 B07680.45;33536 B07680.77;33614 B07680.46;34046 B07680.64;34137 B07680.47;34399 B07680.73;34437 B07680.48;34501 B07680.65;34573 B07680.49"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06682 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-906791) 33554432, degreeTerms% "06682 1;06683 -1;25065 -1;25249 -1;25433 -1;25494 -1;28658 -1;28790 -1;29352 -1;29508 -1;28668 -1;28800 -1;29363 -1;29519 -1;31519 -1;31557 -1;31902 -1;31947 -1;32337 -1;32385 -1;32859 -1;32917 -1;33525 -1;33603 -1;34034 -1;34125 -1;33536 -1;33614 -1;34046 -1;34137 -1;34399 -1;34437 -1;34501 -1;34573 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06683 B07680.17;25065 B07680.80;25249 B07680.34;25433 B07680.58;25494 B07680.35;28658 B07680.70;28790 B07680.36;29352 B07680.59;29508 B07680.37;28668 B07680.76;28800 B07680.38;29363 B07680.60;29519 B07680.39;31519 B07680.71;31557 B07680.40;31902 B07680.61;31947 B07680.41;32337 B07680.79;32385 B07680.42;32859 B07680.62;32917 B07680.43;33525 B07680.72;33603 B07680.44;34034 B07680.63;34125 B07680.45;33536 B07680.77;33614 B07680.46;34046 B07680.64;34137 B07680.47;34399 B07680.73;34437 B07680.48;34501 B07680.65;34573 B07680.49"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03170 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2048155) 67108864, degreeTerms% "03170 1;03174 -1;06695 -1;08093 -1;10466 -1;11511 -1;10501 -1;11510 -1;13866 -1;14354 -1;12921 -1;14519 -1;14719 -1;15175 -1;14750 -1;15174 -1;15477 -1;15661 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03174 B07680.0;06695 B07680.106;08093 B07680.81;10501 B07680.92;11510 B07680.83;10466 B07680.93;11511 B07680.107;13866 B07680.108;14354 B07680.87;12921 B07680.109;14519 B07680.4;14750 B07680.7;15174 B07680.8;14719 B07680.11;15175 B07680.110;15477 B07680.111;15661 B07680.16"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03170 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1751693) 67108864, degreeTerms% "03170 1;03175 -1;06694 -1;08093 -1;10499 -1;11511 -1;10464 -1;11510 -1;13865 -1;14354 -1;12919 -1;14519 -1;14748 -1;15175 -1;14717 -1;15174 -1;15475 -1;15661 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03175 B07680.0;06694 B07680.17;08093 B07680.81;10464 B07680.82;11510 B07680.83;10499 B07680.84;11511 B07680.107;13865 B07680.86;14354 B07680.87;12919 B07680.2;14519 B07680.4;14717 B07680.88;15174 B07680.8;14748 B07680.112;15175 B07680.110;15475 B07680.14;15661 B07680.16"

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

end EN.Certificate.ReplayDegreeRows.Rows07712
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07728

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03170 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1666473) 33554432, degreeTerms% "03170 1;03172 -1;08383 -1;10466 -1;10499 -1;11511 -1;11023 -1;13866 -1;13865 -1;14354 -1;11166 -1;14719 -1;14748 -1;15175 -1;11806 -1;15477 -1;15475 -1;15661 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03172 B07680.0;08383 B07680.113;10499 B07680.84;10466 B07680.93;11511 B07680.107;11023 B07680.98;13865 B07680.86;13866 B07680.108;14354 B07680.87;11166 B07680.114;14748 B07680.112;14719 B07680.11;15175 B07680.110;11806 B07680.13;15475 B07680.14;15477 B07680.111;15661 B07680.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03170 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-675269) 67108864, degreeTerms% "03170 1;03173 -1;08382 -1;10501 -1;10464 -1;11510 -1;11023 -1;13866 -1;13865 -1;14354 -1;11165 -1;14750 -1;14717 -1;15174 -1;11806 -1;15477 -1;15475 -1;15661 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03173 B07680.0;08382 B07680.97;10464 B07680.82;10501 B07680.92;11510 B07680.83;11023 B07680.98;13865 B07680.86;13866 B07680.108;14354 B07680.87;11165 B07680.5;14717 B07680.88;14750 B07680.7;15174 B07680.8;11806 B07680.13;15475 B07680.14;15477 B07680.111;15661 B07680.16"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03170 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1081987) 67108864, degreeTerms% "03170 1;03171 -1;09175 -1;12921 -1;12919 -1;14519 -1;11166 -1;14719 -1;14748 -1;15175 -1;11165 -1;14750 -1;14717 -1;15174 -1;11806 -1;15477 -1;15475 -1;15661 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03171 B07680.0;09175 B07680.1;12919 B07680.2;12921 B07680.109;14519 B07680.4;11165 B07680.5;14717 B07680.88;14750 B07680.7;15174 B07680.8;11166 B07680.114;14748 B07680.112;14719 B07680.11;15175 B07680.110;11806 B07680.13;15475 B07680.14;15477 B07680.111;15661 B07680.16"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06689 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-671573) 33554432, degreeTerms% "06689 1;06695 -1;16621 -1;17396 -1;18744 -1;19807 -1;18750 -1;19814 -1;23082 -1;23426 -1;22372 -1;24418 -1;26325 -1;27204 -1;26348 -1;27212 -1;30676 -1;31204 -1;25250 -1;25495 -1;28791 -1;29509 -1;28799 -1;29518 -1;31558 -1;31948 -1;32386 -1;32918 -1;33604 -1;34126 -1;33613 -1;34136 -1;34438 -1;34574 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06695 B07680.17;16621 B07680.18;17396 B07680.19;18744 B07680.20;19807 B07680.21;18750 B07680.22;19814 B07680.23;23082 B07680.24;23426 B07680.25;22372 B07680.26;24418 B07680.27;26325 B07680.28;27204 B07680.29;26348 B07680.30;27212 B07680.31;30676 B07680.32;31204 B07680.33;25250 B07680.34;25495 B07680.35;28791 B07680.36;29509 B07680.37;28799 B07680.38;29518 B07680.39;31558 B07680.40;31948 B07680.41;32386 B07680.42;32918 B07680.43;33604 B07680.44;34126 B07680.45;33613 B07680.46;34136 B07680.47;34438 B07680.48;34574 B07680.49"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06689 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1915791) 67108864, degreeTerms% "06689 1;06694 -1;17241 -1;17396 -1;19610 -1;19807 -1;19618 -1;19814 -1;23333 -1;23426 -1;24338 -1;24418 -1;27059 -1;27204 -1;27075 -1;27212 -1;31156 -1;31204 -1;25434 -1;25495 -1;29353 -1;29509 -1;29362 -1;29518 -1;31903 -1;31948 -1;32860 -1;32918 -1;34035 -1;34126 -1;34045 -1;34136 -1;34502 -1;34574 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06694 B07680.17;17241 B07680.50;17396 B07680.19;19610 B07680.51;19807 B07680.21;19618 B07680.52;19814 B07680.23;23333 B07680.53;23426 B07680.25;24338 B07680.54;24418 B07680.27;27059 B07680.55;27204 B07680.29;27075 B07680.56;27212 B07680.31;31156 B07680.57;31204 B07680.33;25434 B07680.58;25495 B07680.35;29353 B07680.59;29509 B07680.37;29362 B07680.60;29518 B07680.39;31903 B07680.61;31948 B07680.41;32860 B07680.62;32918 B07680.43;34035 B07680.63;34126 B07680.45;34045 B07680.64;34136 B07680.47;34502 B07680.65;34574 B07680.49"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06689 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-142095) 67108864, degreeTerms% "06689 1;06693 -1;18474 -1;18744 -1;19610 -1;19807 -1;22814 -1;23082 -1;23333 -1;23426 -1;26114 -1;26325 -1;27059 -1;27204 -1;30636 -1;30676 -1;31156 -1;31204 -1;28659 -1;28791 -1;29353 -1;29509 -1;31520 -1;31558 -1;31903 -1;31948 -1;33526 -1;33604 -1;34035 -1;34126 -1;34400 -1;34438 -1;34502 -1;34574 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06693 B07680.17;18474 B07680.66;18744 B07680.20;19610 B07680.51;19807 B07680.21;22814 B07680.67;23082 B07680.24;23333 B07680.53;23426 B07680.25;26114 B07680.68;26325 B07680.28;27059 B07680.55;27204 B07680.29;30636 B07680.69;30676 B07680.32;31156 B07680.57;31204 B07680.33;28659 B07680.70;28791 B07680.36;29353 B07680.59;29509 B07680.37;31520 B07680.71;31558 B07680.40;31903 B07680.61;31948 B07680.41;33526 B07680.72;33604 B07680.44;34035 B07680.63;34126 B07680.45;34400 B07680.73;34438 B07680.48;34502 B07680.65;34574 B07680.49"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06689 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (64895) 8388608, degreeTerms% "06689 1;06692 -1;18479 -1;18750 -1;19618 -1;19814 -1;22814 -1;23082 -1;23333 -1;23426 -1;26127 -1;26348 -1;27075 -1;27212 -1;30636 -1;30676 -1;31156 -1;31204 -1;28667 -1;28799 -1;29362 -1;29518 -1;31520 -1;31558 -1;31903 -1;31948 -1;33535 -1;33613 -1;34045 -1;34136 -1;34400 -1;34438 -1;34502 -1;34574 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06692 B07680.17;18479 B07680.74;18750 B07680.22;19618 B07680.52;19814 B07680.23;22814 B07680.67;23082 B07680.24;23333 B07680.53;23426 B07680.25;26127 B07680.75;26348 B07680.30;27075 B07680.56;27212 B07680.31;30636 B07680.69;30676 B07680.32;31156 B07680.57;31204 B07680.33;28667 B07680.76;28799 B07680.38;29362 B07680.60;29518 B07680.39;31520 B07680.71;31558 B07680.40;31903 B07680.61;31948 B07680.41;33535 B07680.77;33613 B07680.46;34045 B07680.64;34136 B07680.47;34400 B07680.73;34438 B07680.48;34502 B07680.65;34574 B07680.49"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06689 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-5910105) 67108864, degreeTerms% "06689 1;06691 -1;21940 -1;22372 -1;24338 -1;24418 -1;26114 -1;26325 -1;27059 -1;27204 -1;26127 -1;26348 -1;27075 -1;27212 -1;30636 -1;30676 -1;31156 -1;31204 -1;32338 -1;32386 -1;32860 -1;32918 -1;33526 -1;33604 -1;34035 -1;34126 -1;33535 -1;33613 -1;34045 -1;34136 -1;34400 -1;34438 -1;34502 -1;34574 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06691 B07680.17;21940 B07680.78;22372 B07680.26;24338 B07680.54;24418 B07680.27;26114 B07680.68;26325 B07680.28;27059 B07680.55;27204 B07680.29;26127 B07680.75;26348 B07680.30;27075 B07680.56;27212 B07680.31;30636 B07680.69;30676 B07680.32;31156 B07680.57;31204 B07680.33;32338 B07680.79;32386 B07680.42;32860 B07680.62;32918 B07680.43;33526 B07680.72;33604 B07680.44;34035 B07680.63;34126 B07680.45;33535 B07680.77;33613 B07680.46;34045 B07680.64;34136 B07680.47;34400 B07680.73;34438 B07680.48;34502 B07680.65;34574 B07680.49"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06689 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1054735) 33554432, degreeTerms% "06689 1;06690 -1;25066 -1;25250 -1;25434 -1;25495 -1;28659 -1;28791 -1;29353 -1;29509 -1;28667 -1;28799 -1;29362 -1;29518 -1;31520 -1;31558 -1;31903 -1;31948 -1;32338 -1;32386 -1;32860 -1;32918 -1;33526 -1;33604 -1;34035 -1;34126 -1;33535 -1;33613 -1;34045 -1;34136 -1;34400 -1;34438 -1;34502 -1;34574 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06690 B07680.17;25066 B07680.80;25250 B07680.34;25434 B07680.58;25495 B07680.35;28659 B07680.70;28791 B07680.36;29353 B07680.59;29509 B07680.37;28667 B07680.76;28799 B07680.38;29362 B07680.60;29518 B07680.39;31520 B07680.71;31558 B07680.40;31903 B07680.61;31948 B07680.41;32338 B07680.79;32386 B07680.42;32860 B07680.62;32918 B07680.43;33526 B07680.72;33604 B07680.44;34035 B07680.63;34126 B07680.45;33535 B07680.77;33613 B07680.46;34045 B07680.64;34136 B07680.47;34400 B07680.73;34438 B07680.48;34502 B07680.65;34574 B07680.49"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03191 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1849247) 33554432, degreeTerms% "03191 1;03196 -1;06702 -1;08100 -1;10473 -1;11517 -1;10529 -1;11562 -1;13873 -1;14360 -1;12900 -1;14515 -1;14712 -1;15168 -1;14843 -1;15218 -1;15484 -1;15668 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03196 B07680.0;06702 B07680.17;08100 B07680.81;10473 B07680.82;11517 B07680.83;10529 B07680.84;11562 B07680.85;13873 B07680.86;14360 B07680.87;12900 B07680.2;14515 B07680.115;14712 B07680.6;15168 B07680.8;14843 B07680.10;15218 B07680.110;15484 B07680.14;15668 B07680.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03191 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-709447) 33554432, degreeTerms% "03191 1;03195 -1;06727 -1;08100 -1;10548 -1;11517 -1;10569 -1;11562 -1;13944 -1;14360 -1;12865 -1;14515 -1;14743 -1;15168 -1;14770 -1;15218 -1;15497 -1;15668 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03195 B07680.0;06727 B07680.91;08100 B07680.81;10548 B07680.92;11517 B07680.83;10569 B07680.93;11562 B07680.85;13944 B07680.94;14360 B07680.87;12865 B07680.3;14515 B07680.115;14743 B07680.7;15168 B07680.8;14770 B07680.11;15218 B07680.110;15497 B07680.15;15668 B07680.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03191 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-633345) 8388608, degreeTerms% "03191 1;03194 -1;08390 -1;10473 -1;10548 -1;11517 -1;11043 -1;13873 -1;13944 -1;14360 -1;11145 -1;14712 -1;14743 -1;15168 -1;11818 -1;15484 -1;15497 -1;15668 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03194 B07680.0;08390 B07680.97;10473 B07680.82;10548 B07680.92;11517 B07680.83;11043 B07680.98;13873 B07680.86;13944 B07680.94;14360 B07680.87;11145 B07680.5;14712 B07680.6;14743 B07680.7;15168 B07680.8;11818 B07680.13;15484 B07680.14;15497 B07680.15;15668 B07680.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03191 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1592919) 67108864, degreeTerms% "03191 1;03193 -1;08463 -1;10529 -1;10569 -1;11562 -1;11043 -1;13873 -1;13944 -1;14360 -1;11225 -1;14843 -1;14770 -1;15218 -1;11818 -1;15484 -1;15497 -1;15668 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03193 B07680.0;08463 B07680.102;10529 B07680.84;10569 B07680.93;11562 B07680.85;11043 B07680.98;13873 B07680.86;13944 B07680.94;14360 B07680.87;11225 B07680.114;14843 B07680.10;14770 B07680.11;15218 B07680.110;11818 B07680.13;15484 B07680.14;15497 B07680.15;15668 B07680.16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03191 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-171627) 4194304, degreeTerms% "03191 1;03192 -1;09120 -1;12900 -1;12865 -1;14515 -1;11145 -1;14712 -1;14743 -1;15168 -1;11225 -1;14843 -1;14770 -1;15218 -1;11818 -1;15484 -1;15497 -1;15668 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03192 B07680.0;09120 B07680.116;12900 B07680.2;12865 B07680.3;14515 B07680.115;11145 B07680.5;14712 B07680.6;14743 B07680.7;15168 B07680.8;11225 B07680.114;14843 B07680.10;14770 B07680.11;15218 B07680.110;11818 B07680.13;15484 B07680.14;15497 B07680.15;15668 B07680.16"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06696 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-6037) 1048576, degreeTerms% "06696 1;06702 -1;16622 -1;17397 -1;18745 -1;19808 -1;18754 -1;19817 -1;23083 -1;23427 -1;22369 -1;24417 -1;26324 -1;27203 -1;26351 -1;27214 -1;30677 -1;31205 -1;25251 -1;25496 -1;28792 -1;29510 -1;28801 -1;29520 -1;31559 -1;31949 -1;32387 -1;32919 -1;33605 -1;34127 -1;33615 -1;34138 -1;34439 -1;34575 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06702 B07680.17;16622 B07680.18;17397 B07680.19;18745 B07680.20;19808 B07680.21;18754 B07680.22;19817 B07680.23;23083 B07680.24;23427 B07680.25;22369 B07680.26;24417 B07680.27;26324 B07680.28;27203 B07680.29;26351 B07680.30;27214 B07680.31;30677 B07680.32;31205 B07680.33;25251 B07680.34;25496 B07680.35;28792 B07680.36;29510 B07680.37;28801 B07680.38;29520 B07680.39;31559 B07680.40;31949 B07680.41;32387 B07680.42;32919 B07680.43;33605 B07680.44;34127 B07680.45;33615 B07680.46;34138 B07680.47;34439 B07680.48;34575 B07680.49"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨766, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06696 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2364013) 33554432, degreeTerms% "06696 1;06701 -1;17242 -1;17397 -1;19612 -1;19808 -1;19621 -1;19817 -1;23335 -1;23427 -1;24336 -1;24417 -1;27058 -1;27203 -1;27077 -1;27214 -1;31157 -1;31205 -1;25435 -1;25496 -1;29354 -1;29510 -1;29364 -1;29520 -1;31904 -1;31949 -1;32861 -1;32919 -1;34036 -1;34127 -1;34047 -1;34138 -1;34503 -1;34575 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06701 B07680.17;17242 B07680.50;17397 B07680.19;19612 B07680.51;19808 B07680.21;19621 B07680.52;19817 B07680.23;23335 B07680.53;23427 B07680.25;24336 B07680.54;24417 B07680.27;27058 B07680.55;27203 B07680.29;27077 B07680.56;27214 B07680.31;31157 B07680.57;31205 B07680.33;25435 B07680.58;25496 B07680.35;29354 B07680.59;29510 B07680.37;29364 B07680.60;29520 B07680.39;31904 B07680.61;31949 B07680.41;32861 B07680.62;32919 B07680.43;34036 B07680.63;34127 B07680.45;34047 B07680.64;34138 B07680.47;34503 B07680.65;34575 B07680.49"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00766.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07728
end
