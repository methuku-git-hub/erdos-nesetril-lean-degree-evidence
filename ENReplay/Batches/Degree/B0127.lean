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
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758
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
namespace EN.Certificate.ReplayDegreeRows.Rows08128

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06954 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-642993) 33554432, degreeTerms% "06954 1;06958 -1;17271 -1;17442 -1;19702 -2;19880 -2;23400 -1;23471 -1;24391 -1;24446 -1;27163 -2;27271 -2;31218 -1;31275 -1;25470 -1;25561 -1;29451 -2;29620 -2;31955 -1;32013 -1;32992 -1;33061 -1;34248 -2;34353 -2;34626 -1;34676 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06958 B08064.0;17271 B08064.108;17442 B08064.65;19702 B08064.83;19880 B08064.67;19702 B08064.84;19880 B08064.69;23400 B08064.85;23471 B08064.71;24391 B08064.86;24446 B08064.73;27163 B08064.87;27271 B08064.75;27163 B08064.88;27271 B08064.77;31218 B08064.89;31275 B08064.79;25470 B08064.3;25561 B08064.4;29451 B08064.7;29620 B08064.8;29451 B08064.11;29620 B08064.12;31955 B08064.15;32013 B08064.16;32992 B08064.19;33061 B08064.20;34248 B08064.23;34353 B08064.24;34248 B08064.27;34353 B08064.28;34626 B08064.31;34676 B08064.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06954 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2586673) 67108864, degreeTerms% "06954 1;06957 -1;18596 -1;18819 -1;19702 -1;19880 -1;22869 -1;23153 -1;23400 -1;23471 -1;26258 -1;26412 -1;27163 -1;27271 -1;30688 -1;30735 -1;31218 -1;31275 -1;28743 -1;28887 -1;29451 -1;29620 -1;31564 -1;31612 -1;31955 -1;32013 -1;33710 -1;33801 -1;34248 -1;34353 -1;34495 -1;34567 -1;34626 -1;34676 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06957 B08064.90;18596 B08064.91;18819 B08064.113;19702 B08064.83;19880 B08064.67;22869 B08064.92;23153 B08064.70;23400 B08064.85;23471 B08064.71;26258 B08064.93;26412 B08064.115;27163 B08064.87;27271 B08064.75;30688 B08064.94;30735 B08064.78;31218 B08064.89;31275 B08064.79;28743 B08064.5;28887 B08064.6;29451 B08064.7;29620 B08064.8;31564 B08064.13;31612 B08064.14;31955 B08064.15;32013 B08064.16;33710 B08064.21;33801 B08064.22;34248 B08064.23;34353 B08064.24;34495 B08064.29;34567 B08064.30;34626 B08064.31;34676 B08064.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2586673) 67108864, degreeTerms% "06954 1;06957 -1;18596 -1;18819 -1;19702 -1;19880 -1;22869 -1;23153 -1;23400 -1;23471 -1;26258 -1;26412 -1;27163 -1;27271 -1;30688 -1;30735 -1;31218 -1;31275 -1;28743 -1;28887 -1;29451 -1;29620 -1;31564 -1;31612 -1;31955 -1;32013 -1;33710 -1;33801 -1;34248 -1;34353 -1;34495 -1;34567 -1;34626 -1;34676 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06954 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2883) 524288, degreeTerms% "06954 1;06956 -1;22013 -1;22468 -1;24391 -1;24446 -1;26258 -2;26412 -2;27163 -2;27271 -2;30688 -1;30735 -1;31218 -1;31275 -1;32448 -1;32506 -1;32992 -1;33061 -1;33710 -2;33801 -2;34248 -2;34353 -2;34495 -1;34567 -1;34626 -1;34676 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06956 B08064.0;22013 B08064.95;22468 B08064.72;24391 B08064.86;24446 B08064.73;26258 B08064.93;26412 B08064.115;27163 B08064.87;27271 B08064.75;26258 B08064.96;26412 B08064.116;27163 B08064.88;27271 B08064.77;30688 B08064.94;30735 B08064.78;31218 B08064.89;31275 B08064.79;32448 B08064.17;32506 B08064.18;32992 B08064.19;33061 B08064.20;33710 B08064.21;33801 B08064.22;34248 B08064.23;34353 B08064.24;33710 B08064.25;33801 B08064.26;34248 B08064.27;34353 B08064.28;34495 B08064.29;34567 B08064.30;34626 B08064.31;34676 B08064.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06954 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-160071) 67108864, degreeTerms% "06954 1;06955 -1;25098 -1;25283 -1;25470 -1;25561 -1;28743 -2;28887 -2;29451 -2;29620 -2;31564 -1;31612 -1;31955 -1;32013 -1;32448 -1;32506 -1;32992 -1;33061 -1;33710 -2;33801 -2;34248 -2;34353 -2;34495 -1;34567 -1;34626 -1;34676 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06955 B08064.0;25098 B08064.1;25283 B08064.2;25470 B08064.3;25561 B08064.4;28743 B08064.5;28887 B08064.6;29451 B08064.7;29620 B08064.8;28743 B08064.9;28887 B08064.10;29451 B08064.11;29620 B08064.12;31564 B08064.13;31612 B08064.14;31955 B08064.15;32013 B08064.16;32448 B08064.17;32506 B08064.18;32992 B08064.19;33061 B08064.20;33710 B08064.21;33801 B08064.22;34248 B08064.23;34353 B08064.24;33710 B08064.25;33801 B08064.26;34248 B08064.27;34353 B08064.28;34495 B08064.29;34567 B08064.30;34626 B08064.31;34676 B08064.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06960 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (283715) 67108864, degreeTerms% "06960 1;06965 -1;16665 -1;17443 -1;18818 -2;19881 -2;23154 -1;23472 -1;22471 -1;24447 -1;26413 -2;27273 -2;30736 -1;31276 -1;25285 -1;25563 -1;28890 -2;29623 -2;31615 -1;32016 -1;32507 -1;33062 -1;33802 -2;34354 -2;34568 -1;34677 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06965 B08064.0;16665 B08064.64;17443 B08064.65;18818 B08064.66;19881 B08064.67;18818 B08064.68;19881 B08064.69;23154 B08064.70;23472 B08064.71;22471 B08064.72;24447 B08064.117;26413 B08064.74;27273 B08064.75;26413 B08064.76;27273 B08064.77;30736 B08064.78;31276 B08064.79;25285 B08064.2;25563 B08064.4;28890 B08064.6;29623 B08064.8;28890 B08064.10;29623 B08064.12;31615 B08064.14;32016 B08064.16;32507 B08064.18;33062 B08064.20;33802 B08064.22;34354 B08064.24;33802 B08064.26;34354 B08064.28;34568 B08064.30;34677 B08064.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06960 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1083057) 67108864, degreeTerms% "06960 1;06964 -1;17275 -1;17443 -1;19703 -2;19881 -2;23401 -1;23472 -1;24395 -1;24447 -1;27166 -2;27273 -2;31221 -1;31276 -1;25472 -1;25563 -1;29454 -2;29623 -2;31958 -1;32016 -1;32993 -1;33062 -1;34249 -2;34354 -2;34627 -1;34677 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06964 B08064.0;17275 B08064.82;17443 B08064.65;19703 B08064.83;19881 B08064.67;19703 B08064.84;19881 B08064.69;23401 B08064.85;23472 B08064.71;24395 B08064.86;24447 B08064.117;27166 B08064.87;27273 B08064.75;27166 B08064.88;27273 B08064.77;31221 B08064.89;31276 B08064.79;25472 B08064.3;25563 B08064.4;29454 B08064.7;29623 B08064.8;29454 B08064.11;29623 B08064.12;31958 B08064.15;32016 B08064.16;32993 B08064.19;33062 B08064.20;34249 B08064.23;34354 B08064.24;34249 B08064.27;34354 B08064.28;34627 B08064.31;34677 B08064.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06960 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-43859) 16777216, degreeTerms% "06960 1;06963 -1;18593 -1;18818 -1;19703 -1;19881 -1;22870 -1;23154 -1;23401 -1;23472 -1;26257 -1;26413 -1;27166 -1;27273 -1;30691 -1;30736 -1;31221 -1;31276 -1;28746 -1;28890 -1;29454 -1;29623 -1;31567 -1;31615 -1;31958 -1;32016 -1;33711 -1;33802 -1;34249 -1;34354 -1;34496 -1;34568 -1;34627 -1;34677 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06963 B08064.90;18593 B08064.91;18818 B08064.66;19703 B08064.83;19881 B08064.67;22870 B08064.92;23154 B08064.70;23401 B08064.85;23472 B08064.71;26257 B08064.93;26413 B08064.74;27166 B08064.87;27273 B08064.75;30691 B08064.94;30736 B08064.78;31221 B08064.89;31276 B08064.79;28746 B08064.5;28890 B08064.6;29454 B08064.7;29623 B08064.8;31567 B08064.13;31615 B08064.14;31958 B08064.15;32016 B08064.16;33711 B08064.21;33802 B08064.22;34249 B08064.23;34354 B08064.24;34496 B08064.29;34568 B08064.30;34627 B08064.31;34677 B08064.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-43859) 16777216, degreeTerms% "06960 1;06963 -1;18593 -1;18818 -1;19703 -1;19881 -1;22870 -1;23154 -1;23401 -1;23472 -1;26257 -1;26413 -1;27166 -1;27273 -1;30691 -1;30736 -1;31221 -1;31276 -1;28746 -1;28890 -1;29454 -1;29623 -1;31567 -1;31615 -1;31958 -1;32016 -1;33711 -1;33802 -1;34249 -1;34354 -1;34496 -1;34568 -1;34627 -1;34677 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06960 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (108341) 33554432, degreeTerms% "06960 1;06962 -1;22016 -1;22471 -1;24395 -1;24447 -1;26257 -2;26413 -2;27166 -2;27273 -2;30691 -1;30736 -1;31221 -1;31276 -1;32449 -1;32507 -1;32993 -1;33062 -1;33711 -2;33802 -2;34249 -2;34354 -2;34496 -1;34568 -1;34627 -1;34677 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06962 B08064.0;22016 B08064.95;22471 B08064.72;24395 B08064.86;24447 B08064.117;26257 B08064.93;26413 B08064.74;27166 B08064.87;27273 B08064.75;26257 B08064.96;26413 B08064.76;27166 B08064.88;27273 B08064.77;30691 B08064.94;30736 B08064.78;31221 B08064.89;31276 B08064.79;32449 B08064.17;32507 B08064.18;32993 B08064.19;33062 B08064.20;33711 B08064.21;33802 B08064.22;34249 B08064.23;34354 B08064.24;33711 B08064.25;33802 B08064.26;34249 B08064.27;34354 B08064.28;34496 B08064.29;34568 B08064.30;34627 B08064.31;34677 B08064.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06960 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (753533) 67108864, degreeTerms% "06960 1;06961 -1;25100 -1;25285 -1;25472 -1;25563 -1;28746 -2;28890 -2;29454 -2;29623 -2;31567 -1;31615 -1;31958 -1;32016 -1;32449 -1;32507 -1;32993 -1;33062 -1;33711 -2;33802 -2;34249 -2;34354 -2;34496 -1;34568 -1;34627 -1;34677 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06961 B08064.0;25100 B08064.1;25285 B08064.2;25472 B08064.3;25563 B08064.4;28746 B08064.5;28890 B08064.6;29454 B08064.7;29623 B08064.8;28746 B08064.9;28890 B08064.10;29454 B08064.11;29623 B08064.12;31567 B08064.13;31615 B08064.14;31958 B08064.15;32016 B08064.16;32449 B08064.17;32507 B08064.18;32993 B08064.19;33062 B08064.20;33711 B08064.21;33802 B08064.22;34249 B08064.23;34354 B08064.24;33711 B08064.25;33802 B08064.26;34249 B08064.27;34354 B08064.28;34496 B08064.29;34568 B08064.30;34627 B08064.31;34677 B08064.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03345 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1018863) 67108864, degreeTerms% "03345 1;03349 -1;06972 -1;08161 -1;10876 -1;11640 -1;10897 -1;11685 -1;14247 -1;14423 -1;13369 -1;14556 -1;15049 -1;15293 -1;15108 -1;15364 -1;15638 -1;15742 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03349 B08064.33;06972 B08064.49;08161 B08064.34;10876 B08064.50;11640 B08064.36;10897 B08064.51;11685 B08064.38;14247 B08064.52;14423 B08064.40;13369 B08064.53;14556 B08064.99;15049 B08064.54;15293 B08064.44;15108 B08064.55;15364 B08064.102;15638 B08064.56;15742 B08064.119"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03345 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-652845) 33554432, degreeTerms% "03345 1;03354 -1;06860 -1;08161 -1;10730 -1;11640 -1;10797 -1;11685 -1;14107 -1;14423 -1;13237 -1;14556 -1;14884 -1;15293 -1;15019 -1;15364 -1;15569 -1;15742 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03354 B08064.33;06860 B08064.0;08161 B08064.34;10730 B08064.35;11640 B08064.36;10797 B08064.37;11685 B08064.38;14107 B08064.39;14423 B08064.40;13237 B08064.41;14556 B08064.99;14884 B08064.43;15293 B08064.44;15019 B08064.45;15364 B08064.102;15569 B08064.120;15742 B08064.119"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03345 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-400181) 67108864, degreeTerms% "03345 1;03348 -1;08912 -1;10876 -1;10730 -1;11640 -1;13418 -1;14247 -1;14107 -1;14423 -1;13829 -1;15049 -1;14884 -1;15293 -1;15456 -1;15638 -1;15569 -1;15742 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03348 B08064.33;08912 B08064.58;10730 B08064.35;10876 B08064.50;11640 B08064.36;13418 B08064.111;14107 B08064.39;14247 B08064.52;14423 B08064.40;13829 B08064.60;14884 B08064.43;15049 B08064.54;15293 B08064.44;15456 B08064.112;15569 B08064.120;15638 B08064.56;15742 B08064.119"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03345 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-113055) 33554432, degreeTerms% "03345 1;03347 -1;09052 -1;10897 -1;10797 -1;11685 -1;13418 -1;14247 -1;14107 -1;14423 -1;14041 -1;15108 -1;15019 -1;15364 -1;15456 -1;15638 -1;15569 -1;15742 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03347 B08064.33;09052 B08064.105;10797 B08064.37;10897 B08064.51;11685 B08064.38;13418 B08064.111;14107 B08064.39;14247 B08064.52;14423 B08064.40;14041 B08064.63;15019 B08064.45;15108 B08064.55;15364 B08064.102;15456 B08064.112;15569 B08064.120;15638 B08064.56;15742 B08064.119"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03345 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-498321) 33554432, degreeTerms% "03345 1;03346 -1;12105 -1;13369 -1;13237 -1;14556 -1;13829 -1;15049 -1;14884 -1;15293 -1;14041 -1;15108 -1;15019 -1;15364 -1;15456 -1;15638 -1;15569 -1;15742 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03346 B08064.33;12105 B08064.62;13237 B08064.41;13369 B08064.53;14556 B08064.99;13829 B08064.60;14884 B08064.43;15049 B08064.54;15293 B08064.44;14041 B08064.63;15019 B08064.45;15108 B08064.55;15364 B08064.102;15456 B08064.112;15569 B08064.120;15638 B08064.56;15742 B08064.119"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08128
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08144

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06966 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1100699) 67108864, degreeTerms% "06966 1;06972 -1;16666 -1;17444 -1;18820 -1;19882 -1;18823 -1;19886 -1;23156 -1;23473 -1;22479 -1;24448 -1;26415 -1;27274 -1;26424 -1;27281 -1;30737 -1;31281 -1;25299 -1;25575 -1;28898 -1;29639 -1;28904 -1;29645 -1;31616 -1;32021 -1;32517 -1;33078 -1;33821 -1;34381 -1;33825 -1;34385 -1;34586 -1;34678 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06972 B08064.0;16666 B08064.64;17444 B08064.65;18820 B08064.113;19882 B08064.67;18823 B08064.114;19886 B08064.69;23156 B08064.70;23473 B08064.71;22479 B08064.72;24448 B08064.117;26415 B08064.115;27274 B08064.75;26424 B08064.116;27281 B08064.118;30737 B08064.78;31281 B08064.79;25299 B08064.2;25575 B08064.4;28898 B08064.6;29639 B08064.8;28904 B08064.10;29645 B08064.12;31616 B08064.14;32021 B08064.16;32517 B08064.18;33078 B08064.20;33821 B08064.22;34381 B08064.24;33825 B08064.26;34385 B08064.28;34586 B08064.30;34678 B08064.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06966 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-250013) 16777216, degreeTerms% "06966 1;06971 -1;17259 -1;17444 -1;19705 -1;19882 -1;19711 -1;19886 -1;23403 -1;23473 -1;24401 -1;24448 -1;27168 -1;27274 -1;27186 -1;27281 -1;31228 -1;31281 -1;25457 -1;25575 -1;29470 -1;29639 -1;29476 -1;29645 -1;31972 -1;32021 -1;33009 -1;33078 -1;34276 -1;34381 -1;34280 -1;34385 -1;34628 -1;34678 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06971 B08064.0;17259 B08064.108;17444 B08064.65;19705 B08064.83;19882 B08064.67;19711 B08064.84;19886 B08064.69;23403 B08064.85;23473 B08064.71;24401 B08064.86;24448 B08064.117;27168 B08064.87;27274 B08064.75;27186 B08064.88;27281 B08064.118;31228 B08064.89;31281 B08064.79;25457 B08064.109;25575 B08064.4;29470 B08064.7;29639 B08064.8;29476 B08064.11;29645 B08064.12;31972 B08064.15;32021 B08064.16;33009 B08064.19;33078 B08064.20;34276 B08064.23;34381 B08064.24;34280 B08064.27;34385 B08064.28;34628 B08064.31;34678 B08064.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06966 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-55735) 4194304, degreeTerms% "06966 1;06970 -1;18597 -1;18820 -1;19705 -1;19882 -1;22872 -1;23156 -1;23403 -1;23473 -1;26261 -1;26415 -1;27168 -1;27274 -1;30692 -1;30737 -1;31228 -1;31281 -1;28754 -1;28898 -1;29470 -1;29639 -1;31574 -1;31616 -1;31972 -1;32021 -1;33730 -1;33821 -1;34276 -1;34381 -1;34514 -1;34586 -1;34628 -1;34678 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06970 B08064.0;18597 B08064.91;18820 B08064.113;19705 B08064.83;19882 B08064.67;22872 B08064.92;23156 B08064.70;23403 B08064.85;23473 B08064.71;26261 B08064.93;26415 B08064.115;27168 B08064.87;27274 B08064.75;30692 B08064.94;30737 B08064.78;31228 B08064.89;31281 B08064.79;28754 B08064.5;28898 B08064.6;29470 B08064.7;29639 B08064.8;31574 B08064.13;31616 B08064.14;31972 B08064.15;32021 B08064.16;33730 B08064.21;33821 B08064.22;34276 B08064.23;34381 B08064.24;34514 B08064.29;34586 B08064.30;34628 B08064.31;34678 B08064.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06966 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-414261) 33554432, degreeTerms% "06966 1;06969 -1;18609 -1;18823 -1;19711 -1;19886 -1;22872 -1;23156 -1;23403 -1;23473 -1;26279 -1;26424 -1;27186 -1;27281 -1;30692 -1;30737 -1;31228 -1;31281 -1;28760 -1;28904 -1;29476 -1;29645 -1;31574 -1;31616 -1;31972 -1;32021 -1;33734 -1;33825 -1;34280 -1;34385 -1;34514 -1;34586 -1;34628 -1;34678 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06969 B08064.0;18609 B08064.110;18823 B08064.114;19711 B08064.84;19886 B08064.69;22872 B08064.92;23156 B08064.70;23403 B08064.85;23473 B08064.71;26279 B08064.96;26424 B08064.116;27186 B08064.88;27281 B08064.118;30692 B08064.94;30737 B08064.78;31228 B08064.89;31281 B08064.79;28760 B08064.9;28904 B08064.10;29476 B08064.11;29645 B08064.12;31574 B08064.13;31616 B08064.14;31972 B08064.15;32021 B08064.16;33734 B08064.25;33825 B08064.26;34280 B08064.27;34385 B08064.28;34514 B08064.29;34586 B08064.30;34628 B08064.31;34678 B08064.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06966 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-802137) 67108864, degreeTerms% "06966 1;06968 -1;22024 -1;22479 -1;24401 -1;24448 -1;26261 -1;26415 -1;27168 -1;27274 -1;26279 -1;26424 -1;27186 -1;27281 -1;30692 -1;30737 -1;31228 -1;31281 -1;32459 -1;32517 -1;33009 -1;33078 -1;33730 -1;33821 -1;34276 -1;34381 -1;33734 -1;33825 -1;34280 -1;34385 -1;34514 -1;34586 -1;34628 -1;34678 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06968 B08064.0;22024 B08064.95;22479 B08064.72;24401 B08064.86;24448 B08064.117;26261 B08064.93;26415 B08064.115;27168 B08064.87;27274 B08064.75;26279 B08064.96;26424 B08064.116;27186 B08064.88;27281 B08064.118;30692 B08064.94;30737 B08064.78;31228 B08064.89;31281 B08064.79;32459 B08064.17;32517 B08064.18;33009 B08064.19;33078 B08064.20;33730 B08064.21;33821 B08064.22;34276 B08064.23;34381 B08064.24;33734 B08064.25;33825 B08064.26;34280 B08064.27;34385 B08064.28;34514 B08064.29;34586 B08064.30;34628 B08064.31;34678 B08064.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06966 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-92485) 8388608, degreeTerms% "06966 1;06967 -1;25114 -1;25299 -1;25457 -1;25575 -1;28754 -1;28898 -1;29470 -1;29639 -1;28760 -1;28904 -1;29476 -1;29645 -1;31574 -1;31616 -1;31972 -1;32021 -1;32459 -1;32517 -1;33009 -1;33078 -1;33730 -1;33821 -1;34276 -1;34381 -1;33734 -1;33825 -1;34280 -1;34385 -1;34514 -1;34586 -1;34628 -1;34678 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06967 B08064.0;25114 B08064.1;25299 B08064.2;25457 B08064.109;25575 B08064.4;28754 B08064.5;28898 B08064.6;29470 B08064.7;29639 B08064.8;28760 B08064.9;28904 B08064.10;29476 B08064.11;29645 B08064.12;31574 B08064.13;31616 B08064.14;31972 B08064.15;32021 B08064.16;32459 B08064.17;32517 B08064.18;33009 B08064.19;33078 B08064.20;33730 B08064.21;33821 B08064.22;34276 B08064.23;34381 B08064.24;33734 B08064.25;33825 B08064.26;34280 B08064.27;34385 B08064.28;34514 B08064.29;34586 B08064.30;34628 B08064.31;34678 B08064.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03363 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-225461) 67108864, degreeTerms% "03363 1;03366 -1;06978 -1;08166 -1;10883 -2;11647 -2;14253 -1;14429 -1;13375 -1;14566 -1;15063 -2;15312 -2;15644 -1;15747 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03366 B08064.33;06978 B08064.49;08166 B08064.34;10883 B08064.50;11647 B08064.36;10883 B08064.51;11647 B08064.38;14253 B08064.52;14429 B08064.40;13375 B08064.53;14566 B08064.99;15063 B08064.54;15312 B08064.44;15063 B08064.55;15312 B08064.46;15644 B08064.56;15747 B08064.119"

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03363 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-332161) 67108864, degreeTerms% "03363 1;03370 -1;06866 -1;08166 -1;10742 -2;11647 -2;14113 -1;14429 -1;13243 -1;14566 -1;14910 -2;15312 -2;15574 -1;15747 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03370 B08064.33;06866 B08064.0;08166 B08064.34;10742 B08064.35;11647 B08064.36;10742 B08064.37;11647 B08064.38;14113 B08064.39;14429 B08064.40;13243 B08064.41;14566 B08064.99;14910 B08064.43;15312 B08064.44;14910 B08064.45;15312 B08064.46;15574 B08064.120;15747 B08064.119"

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03363 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-142629) 67108864, degreeTerms% "03363 1;03365 -1;08946 -1;10883 -1;10742 -1;11647 -1;13424 -1;14253 -1;14113 -1;14429 -1;13884 -1;15063 -1;14910 -1;15312 -1;15462 -1;15644 -1;15574 -1;15747 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03365 B08064.57;08946 B08064.58;10742 B08064.35;10883 B08064.50;11647 B08064.36;13424 B08064.59;14113 B08064.39;14253 B08064.52;14429 B08064.40;13884 B08064.60;14910 B08064.43;15063 B08064.54;15312 B08064.44;15462 B08064.61;15574 B08064.120;15644 B08064.56;15747 B08064.119"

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

noncomputable def row9 : WeightedRow := ⟨mkRat (-142629) 67108864, degreeTerms% "03363 1;03365 -1;08946 -1;10883 -1;10742 -1;11647 -1;13424 -1;14253 -1;14113 -1;14429 -1;13884 -1;15063 -1;14910 -1;15312 -1;15462 -1;15644 -1;15574 -1;15747 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03363 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1766393) 67108864, degreeTerms% "03363 1;03364 -1;12111 -1;13375 -1;13243 -1;14566 -1;13884 -2;15063 -2;14910 -2;15312 -2;15462 -1;15644 -1;15574 -1;15747 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03364 B08064.33;12111 B08064.62;13243 B08064.41;13375 B08064.53;14566 B08064.99;13884 B08064.60;14910 B08064.43;15063 B08064.54;15312 B08064.44;13884 B08064.63;14910 B08064.45;15063 B08064.55;15312 B08064.46;15462 B08064.61;15574 B08064.120;15644 B08064.56;15747 B08064.119"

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
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06973 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-620257) 67108864, degreeTerms% "06973 1;06978 -1;16667 -1;17445 -1;18821 -2;19883 -2;23157 -1;23474 -1;22480 -1;24450 -1;26417 -2;27277 -2;30738 -1;31282 -1;25300 -1;25576 -1;28899 -2;29640 -2;31617 -1;32022 -1;32518 -1;33079 -1;33822 -2;34382 -2;34587 -1;34679 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06978 B08064.0;16667 B08064.64;17445 B08064.65;18821 B08064.113;19883 B08064.67;18821 B08064.114;19883 B08064.69;23157 B08064.70;23474 B08064.71;22480 B08064.72;24450 B08064.117;26417 B08064.115;27277 B08064.75;26417 B08064.116;27277 B08064.77;30738 B08064.78;31282 B08064.79;25300 B08064.2;25576 B08064.4;28899 B08064.6;29640 B08064.8;28899 B08064.10;29640 B08064.12;31617 B08064.14;32022 B08064.16;32518 B08064.18;33079 B08064.20;33822 B08064.22;34382 B08064.24;33822 B08064.26;34382 B08064.28;34587 B08064.30;34679 B08064.32"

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
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06973 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-318157) 33554432, degreeTerms% "06973 1;06977 -1;17260 -1;17445 -1;19706 -2;19883 -2;23404 -1;23474 -1;24402 -1;24450 -1;27171 -2;27277 -2;31229 -1;31282 -1;25458 -1;25576 -1;29471 -2;29640 -2;31973 -1;32022 -1;33010 -1;33079 -1;34277 -2;34382 -2;34629 -1;34679 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06977 B08064.0;17260 B08064.108;17445 B08064.65;19706 B08064.83;19883 B08064.67;19706 B08064.84;19883 B08064.69;23404 B08064.85;23474 B08064.71;24402 B08064.86;24450 B08064.117;27171 B08064.87;27277 B08064.75;27171 B08064.88;27277 B08064.77;31229 B08064.89;31282 B08064.79;25458 B08064.109;25576 B08064.4;29471 B08064.7;29640 B08064.8;29471 B08064.11;29640 B08064.12;31973 B08064.15;32022 B08064.16;33010 B08064.19;33079 B08064.20;34277 B08064.23;34382 B08064.24;34277 B08064.27;34382 B08064.28;34629 B08064.31;34679 B08064.32"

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
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06973 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-15443) 67108864, degreeTerms% "06973 1;06976 -1;18600 -1;18821 -1;19706 -1;19883 -1;22873 -1;23157 -1;23404 -1;23474 -1;26265 -1;26417 -1;27171 -1;27277 -1;30693 -1;30738 -1;31229 -1;31282 -1;28755 -1;28899 -1;29471 -1;29640 -1;31575 -1;31617 -1;31973 -1;32022 -1;33731 -1;33822 -1;34277 -1;34382 -1;34515 -1;34587 -1;34629 -1;34679 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06976 B08064.90;18600 B08064.91;18821 B08064.113;19706 B08064.83;19883 B08064.67;22873 B08064.92;23157 B08064.70;23404 B08064.85;23474 B08064.71;26265 B08064.93;26417 B08064.115;27171 B08064.87;27277 B08064.75;30693 B08064.94;30738 B08064.78;31229 B08064.89;31282 B08064.79;28755 B08064.5;28899 B08064.6;29471 B08064.7;29640 B08064.8;31575 B08064.13;31617 B08064.14;31973 B08064.15;32022 B08064.16;33731 B08064.21;33822 B08064.22;34277 B08064.23;34382 B08064.24;34515 B08064.29;34587 B08064.30;34629 B08064.31;34679 B08064.32"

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

noncomputable def row14 : WeightedRow := ⟨mkRat (-15443) 67108864, degreeTerms% "06973 1;06976 -1;18600 -1;18821 -1;19706 -1;19883 -1;22873 -1;23157 -1;23404 -1;23474 -1;26265 -1;26417 -1;27171 -1;27277 -1;30693 -1;30738 -1;31229 -1;31282 -1;28755 -1;28899 -1;29471 -1;29640 -1;31575 -1;31617 -1;31973 -1;32022 -1;33731 -1;33822 -1;34277 -1;34382 -1;34515 -1;34587 -1;34629 -1;34679 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06973 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-461045) 16777216, degreeTerms% "06973 1;06975 -1;22025 -1;22480 -1;24402 -1;24450 -1;26265 -2;26417 -2;27171 -2;27277 -2;30693 -1;30738 -1;31229 -1;31282 -1;32460 -1;32518 -1;33010 -1;33079 -1;33731 -2;33822 -2;34277 -2;34382 -2;34515 -1;34587 -1;34629 -1;34679 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06975 B08064.0;22025 B08064.95;22480 B08064.72;24402 B08064.86;24450 B08064.117;26265 B08064.93;26417 B08064.115;27171 B08064.87;27277 B08064.75;26265 B08064.96;26417 B08064.116;27171 B08064.88;27277 B08064.77;30693 B08064.94;30738 B08064.78;31229 B08064.89;31282 B08064.79;32460 B08064.17;32518 B08064.18;33010 B08064.19;33079 B08064.20;33731 B08064.21;33822 B08064.22;34277 B08064.23;34382 B08064.24;33731 B08064.25;33822 B08064.26;34277 B08064.27;34382 B08064.28;34515 B08064.29;34587 B08064.30;34629 B08064.31;34679 B08064.32"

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

end EN.Certificate.ReplayDegreeRows.Rows08144
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08160

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06973 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-313733) 16777216, degreeTerms% "06973 1;06974 -1;25115 -1;25300 -1;25458 -1;25576 -1;28755 -2;28899 -2;29471 -2;29640 -2;31575 -1;31617 -1;31973 -1;32022 -1;32460 -1;32518 -1;33010 -1;33079 -1;33731 -2;33822 -2;34277 -2;34382 -2;34515 -1;34587 -1;34629 -1;34679 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06974 B08064.0;25115 B08064.1;25300 B08064.2;25458 B08064.109;25576 B08064.4;28755 B08064.5;28899 B08064.6;29471 B08064.7;29640 B08064.8;28755 B08064.9;28899 B08064.10;29471 B08064.11;29640 B08064.12;31575 B08064.13;31617 B08064.14;31973 B08064.15;32022 B08064.16;32460 B08064.17;32518 B08064.18;33010 B08064.19;33079 B08064.20;33731 B08064.21;33822 B08064.22;34277 B08064.23;34382 B08064.24;33731 B08064.25;33822 B08064.26;34277 B08064.27;34382 B08064.28;34515 B08064.29;34587 B08064.30;34629 B08064.31;34679 B08064.32"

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03382 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1124905) 67108864, degreeTerms% "03382 1;03386 -1;06985 -1;08173 -1;10890 -1;11653 -1;10904 -1;11698 -1;14260 -1;14435 -1;13337 -1;14561 -1;15056 -1;15305 -1;15082 -1;15369 -1;15651 -1;15753 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03386 B08064.33;06985 B08064.49;08173 B08064.34;10890 B08064.50;11653 B08064.36;10904 B08064.51;11698 B08064.38;14260 B08064.52;14435 B08064.40;13337 B08064.53;14561 B08064.42;15056 B08064.54;15305 B08064.44;15082 B08064.55;15369 B08064.46;15651 B08064.56;15753 B08064.119"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03382 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-251659) 33554432, degreeTerms% "03382 1;03391 -1;06873 -1;08173 -1;10749 -1;11653 -1;10803 -1;11698 -1;14127 -1;14435 -1;13155 -1;14561 -1;14896 -1;15305 -1;14971 -1;15369 -1;15580 -1;15753 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03391 B08064.33;06873 B08064.0;08173 B08064.34;10749 B08064.35;11653 B08064.36;10803 B08064.37;11698 B08064.38;14127 B08064.39;14435 B08064.40;13155 B08064.41;14561 B08064.42;14896 B08064.43;15305 B08064.44;14971 B08064.45;15369 B08064.46;15580 B08064.120;15753 B08064.119"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03382 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-291263) 67108864, degreeTerms% "03382 1;03385 -1;08953 -1;10890 -1;10749 -1;11653 -1;13431 -1;14260 -1;14127 -1;14435 -1;13856 -1;15056 -1;14896 -1;15305 -1;15469 -1;15651 -1;15580 -1;15753 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03385 B08064.33;08953 B08064.58;10749 B08064.35;10890 B08064.50;11653 B08064.36;13431 B08064.59;14127 B08064.39;14260 B08064.52;14435 B08064.40;13856 B08064.60;14896 B08064.43;15056 B08064.54;15305 B08064.44;15469 B08064.61;15580 B08064.120;15651 B08064.56;15753 B08064.119"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03382 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-593863) 16777216, degreeTerms% "03382 1;03384 -1;09059 -1;10904 -1;10803 -1;11698 -1;13431 -1;14260 -1;14127 -1;14435 -1;13995 -1;15082 -1;14971 -1;15369 -1;15469 -1;15651 -1;15580 -1;15753 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03384 B08064.33;09059 B08064.105;10803 B08064.37;10904 B08064.51;11698 B08064.38;13431 B08064.59;14127 B08064.39;14260 B08064.52;14435 B08064.40;13995 B08064.63;14971 B08064.45;15082 B08064.55;15369 B08064.46;15469 B08064.61;15580 B08064.120;15651 B08064.56;15753 B08064.119"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03382 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1364089) 67108864, degreeTerms% "03382 1;03383 -1;12046 -1;13337 -1;13155 -1;14561 -1;13856 -1;15056 -1;14896 -1;15305 -1;13995 -1;15082 -1;14971 -1;15369 -1;15469 -1;15651 -1;15580 -1;15753 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03383 B08064.33;12046 B08064.62;13155 B08064.41;13337 B08064.53;14561 B08064.42;13856 B08064.60;14896 B08064.43;15056 B08064.54;15305 B08064.44;13995 B08064.63;14971 B08064.45;15082 B08064.55;15369 B08064.46;15469 B08064.61;15580 B08064.120;15651 B08064.56;15753 B08064.119"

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
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06979 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (47685) 33554432, degreeTerms% "06979 1;06985 -1;16668 -1;17446 -1;18822 -1;19884 -1;18824 -1;19888 -1;23158 -1;23475 -1;22474 -1;24449 -1;26416 -1;27276 -1;26420 -1;27282 -1;30739 -1;31283 -1;25301 -1;25577 -1;28900 -1;29641 -1;28905 -1;29646 -1;31618 -1;32023 -1;32519 -1;33080 -1;33823 -1;34383 -1;33826 -1;34386 -1;34588 -1;34680 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06985 B08064.0;16668 B08064.64;17446 B08064.65;18822 B08064.113;19884 B08064.67;18824 B08064.114;19888 B08064.69;23158 B08064.70;23475 B08064.71;22474 B08064.72;24449 B08064.73;26416 B08064.115;27276 B08064.75;26420 B08064.116;27282 B08064.77;30739 B08064.78;31283 B08064.79;25301 B08064.2;25577 B08064.4;28900 B08064.6;29641 B08064.8;28905 B08064.10;29646 B08064.12;31618 B08064.14;32023 B08064.16;32519 B08064.18;33080 B08064.20;33823 B08064.22;34383 B08064.24;33826 B08064.26;34386 B08064.28;34588 B08064.30;34680 B08064.32"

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
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06979 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (72487) 67108864, degreeTerms% "06979 1;06984 -1;17261 -1;17446 -1;19708 -1;19884 -1;19713 -1;19888 -1;23406 -1;23475 -1;24397 -1;24449 -1;27170 -1;27276 -1;27182 -1;27282 -1;31230 -1;31283 -1;25460 -1;25577 -1;29472 -1;29641 -1;29477 -1;29646 -1;31974 -1;32023 -1;33011 -1;33080 -1;34278 -1;34383 -1;34281 -1;34386 -1;34630 -1;34680 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06984 B08064.0;17261 B08064.108;17446 B08064.65;19708 B08064.83;19884 B08064.67;19713 B08064.84;19888 B08064.69;23406 B08064.85;23475 B08064.71;24397 B08064.86;24449 B08064.73;27170 B08064.87;27276 B08064.75;27182 B08064.88;27282 B08064.77;31230 B08064.89;31283 B08064.79;25460 B08064.109;25577 B08064.4;29472 B08064.7;29641 B08064.8;29477 B08064.11;29646 B08064.12;31974 B08064.15;32023 B08064.16;33011 B08064.19;33080 B08064.20;34278 B08064.23;34383 B08064.24;34281 B08064.27;34386 B08064.28;34630 B08064.31;34680 B08064.32"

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
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06979 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-798189) 67108864, degreeTerms% "06979 1;06983 -1;18601 -1;18822 -1;19708 -1;19884 -1;22874 -1;23158 -1;23406 -1;23475 -1;26264 -1;26416 -1;27170 -1;27276 -1;30694 -1;30739 -1;31230 -1;31283 -1;28756 -1;28900 -1;29472 -1;29641 -1;31576 -1;31618 -1;31974 -1;32023 -1;33732 -1;33823 -1;34278 -1;34383 -1;34516 -1;34588 -1;34630 -1;34680 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06983 B08064.0;18601 B08064.91;18822 B08064.113;19708 B08064.83;19884 B08064.67;22874 B08064.92;23158 B08064.70;23406 B08064.85;23475 B08064.71;26264 B08064.93;26416 B08064.115;27170 B08064.87;27276 B08064.75;30694 B08064.94;30739 B08064.78;31230 B08064.89;31283 B08064.79;28756 B08064.5;28900 B08064.6;29472 B08064.7;29641 B08064.8;31576 B08064.13;31618 B08064.14;31974 B08064.15;32023 B08064.16;33732 B08064.21;33823 B08064.22;34278 B08064.23;34383 B08064.24;34516 B08064.29;34588 B08064.30;34630 B08064.31;34680 B08064.32"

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
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06979 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-147877) 33554432, degreeTerms% "06979 1;06982 -1;18610 -1;18824 -1;19713 -1;19888 -1;22874 -1;23158 -1;23406 -1;23475 -1;26277 -1;26420 -1;27182 -1;27282 -1;30694 -1;30739 -1;31230 -1;31283 -1;28761 -1;28905 -1;29477 -1;29646 -1;31576 -1;31618 -1;31974 -1;32023 -1;33735 -1;33826 -1;34281 -1;34386 -1;34516 -1;34588 -1;34630 -1;34680 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06982 B08064.0;18610 B08064.110;18824 B08064.114;19713 B08064.84;19888 B08064.69;22874 B08064.92;23158 B08064.70;23406 B08064.85;23475 B08064.71;26277 B08064.96;26420 B08064.116;27182 B08064.88;27282 B08064.77;30694 B08064.94;30739 B08064.78;31230 B08064.89;31283 B08064.79;28761 B08064.9;28905 B08064.10;29477 B08064.11;29646 B08064.12;31576 B08064.13;31618 B08064.14;31974 B08064.15;32023 B08064.16;33735 B08064.25;33826 B08064.26;34281 B08064.27;34386 B08064.28;34516 B08064.29;34588 B08064.30;34630 B08064.31;34680 B08064.32"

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
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06979 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-891763) 67108864, degreeTerms% "06979 1;06981 -1;22019 -1;22474 -1;24397 -1;24449 -1;26264 -1;26416 -1;27170 -1;27276 -1;26277 -1;26420 -1;27182 -1;27282 -1;30694 -1;30739 -1;31230 -1;31283 -1;32461 -1;32519 -1;33011 -1;33080 -1;33732 -1;33823 -1;34278 -1;34383 -1;33735 -1;33826 -1;34281 -1;34386 -1;34516 -1;34588 -1;34630 -1;34680 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06981 B08064.0;22019 B08064.95;22474 B08064.72;24397 B08064.86;24449 B08064.73;26264 B08064.93;26416 B08064.115;27170 B08064.87;27276 B08064.75;26277 B08064.96;26420 B08064.116;27182 B08064.88;27282 B08064.77;30694 B08064.94;30739 B08064.78;31230 B08064.89;31283 B08064.79;32461 B08064.17;32519 B08064.18;33011 B08064.19;33080 B08064.20;33732 B08064.21;33823 B08064.22;34278 B08064.23;34383 B08064.24;33735 B08064.25;33826 B08064.26;34281 B08064.27;34386 B08064.28;34516 B08064.29;34588 B08064.30;34630 B08064.31;34680 B08064.32"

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
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06979 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1147027) 67108864, degreeTerms% "06979 1;06980 -1;25116 -1;25301 -1;25460 -1;25577 -1;28756 -1;28900 -1;29472 -1;29641 -1;28761 -1;28905 -1;29477 -1;29646 -1;31576 -1;31618 -1;31974 -1;32023 -1;32461 -1;32519 -1;33011 -1;33080 -1;33732 -1;33823 -1;34278 -1;34383 -1;33735 -1;33826 -1;34281 -1;34386 -1;34516 -1;34588 -1;34630 -1;34680 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06980 B08064.0;25116 B08064.1;25301 B08064.2;25460 B08064.109;25577 B08064.4;28756 B08064.5;28900 B08064.6;29472 B08064.7;29641 B08064.8;28761 B08064.9;28905 B08064.10;29477 B08064.11;29646 B08064.12;31576 B08064.13;31618 B08064.14;31974 B08064.15;32023 B08064.16;32461 B08064.17;32519 B08064.18;33011 B08064.19;33080 B08064.20;33732 B08064.21;33823 B08064.22;34278 B08064.23;34383 B08064.24;33735 B08064.25;33826 B08064.26;34281 B08064.27;34386 B08064.28;34516 B08064.29;34588 B08064.30;34630 B08064.31;34680 B08064.32"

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03453 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-540281) 33554432, degreeTerms% "03453 1;03457 -1;06992 -1;08195 -1;10883 -1;11678 -1;10909 -1;11723 -1;14267 -1;14458 -1;13382 -1;14585 -1;15063 -1;15350 -1;15113 -1;15400 -1;15676 -1;15777 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03457 B08064.33;06992 B08064.49;08195 B08064.34;10883 B08064.97;11678 B08064.36;10909 B08064.51;11723 B08064.38;14267 B08064.52;14458 B08064.40;13382 B08064.53;14585 B08064.99;15063 B08064.100;15350 B08064.44;15113 B08064.55;15400 B08064.102;15676 B08064.56;15777 B08064.119"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03453 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-231375) 16777216, degreeTerms% "03453 1;03462 -1;06908 -1;08195 -1;10770 -1;11678 -1;10815 -1;11723 -1;14155 -1;14458 -1;13285 -1;14585 -1;14931 -1;15350 -1;15037 -1;15400 -1;15607 -1;15777 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03462 B08064.33;06908 B08064.0;08195 B08064.34;10770 B08064.35;11678 B08064.36;10815 B08064.37;11723 B08064.38;14155 B08064.39;14458 B08064.40;13285 B08064.41;14585 B08064.99;14931 B08064.43;15350 B08064.44;15037 B08064.45;15400 B08064.102;15607 B08064.120;15777 B08064.119"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03453 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-595993) 67108864, degreeTerms% "03453 1;03456 -1;08925 -1;10883 -1;10770 -1;11678 -1;13397 -1;14267 -1;14155 -1;14458 -1;13842 -1;15063 -1;14931 -1;15350 -1;15429 -1;15676 -1;15607 -1;15777 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03456 B08064.33;08925 B08064.58;10770 B08064.35;10883 B08064.97;11678 B08064.36;13397 B08064.111;14155 B08064.39;14267 B08064.52;14458 B08064.40;13842 B08064.60;14931 B08064.43;15063 B08064.100;15350 B08064.44;15429 B08064.112;15607 B08064.120;15676 B08064.56;15777 B08064.119"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03453 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-432101) 67108864, degreeTerms% "03453 1;03455 -1;08992 -1;10909 -1;10815 -1;11723 -1;13397 -1;14267 -1;14155 -1;14458 -1;13929 -1;15113 -1;15037 -1;15400 -1;15429 -1;15676 -1;15607 -1;15777 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03455 B08064.33;08992 B08064.105;10815 B08064.37;10909 B08064.51;11723 B08064.38;13397 B08064.111;14155 B08064.39;14267 B08064.52;14458 B08064.40;13929 B08064.63;15037 B08064.45;15113 B08064.55;15400 B08064.102;15429 B08064.112;15607 B08064.120;15676 B08064.56;15777 B08064.119"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08160
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08176

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03453 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3085947) 67108864, degreeTerms% "03453 1;03454 -1;12129 -1;13382 -1;13285 -1;14585 -1;13842 -1;15063 -1;14931 -1;15350 -1;13929 -1;15113 -1;15037 -1;15400 -1;15429 -1;15676 -1;15607 -1;15777 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03454 B08064.33;12129 B08064.62;13285 B08064.41;13382 B08064.53;14585 B08064.99;13842 B08064.60;14931 B08064.43;15063 B08064.100;15350 B08064.44;13929 B08064.63;15037 B08064.45;15113 B08064.55;15400 B08064.102;15429 B08064.112;15607 B08064.120;15676 B08064.56;15777 B08064.119"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06986 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-123387) 16777216, degreeTerms% "06986 1;06992 -1;16669 -1;17447 -1;18821 -1;19885 -1;18825 -1;19889 -1;23159 -1;23476 -1;22481 -1;24451 -1;26417 -1;27279 -1;26425 -1;27285 -1;30743 -1;31287 -1;25303 -1;25579 -1;28903 -1;29644 -1;28908 -1;29649 -1;31622 -1;32027 -1;32520 -1;33081 -1;33824 -1;34384 -1;33827 -1;34387 -1;34589 -1;34681 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06992 B08064.0;16669 B08064.64;17447 B08064.65;18821 B08064.66;19885 B08064.67;18825 B08064.114;19889 B08064.69;23159 B08064.70;23476 B08064.71;22481 B08064.72;24451 B08064.117;26417 B08064.74;27279 B08064.75;26425 B08064.116;27285 B08064.118;30743 B08064.78;31287 B08064.79;25303 B08064.2;25579 B08064.4;28903 B08064.6;29644 B08064.8;28908 B08064.10;29649 B08064.12;31622 B08064.14;32027 B08064.16;32520 B08064.18;33081 B08064.20;33824 B08064.22;34384 B08064.24;33827 B08064.26;34387 B08064.28;34589 B08064.30;34681 B08064.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06986 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-52791) 16777216, degreeTerms% "06986 1;06991 -1;17267 -1;17447 -1;19709 -1;19885 -1;19714 -1;19889 -1;23407 -1;23476 -1;24405 -1;24451 -1;27173 -1;27279 -1;27188 -1;27285 -1;31234 -1;31287 -1;25466 -1;25579 -1;29475 -1;29644 -1;29480 -1;29649 -1;31978 -1;32027 -1;33012 -1;33081 -1;34279 -1;34384 -1;34282 -1;34387 -1;34631 -1;34681 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06991 B08064.0;17267 B08064.108;17447 B08064.65;19709 B08064.83;19885 B08064.67;19714 B08064.84;19889 B08064.69;23407 B08064.85;23476 B08064.71;24405 B08064.86;24451 B08064.117;27173 B08064.87;27279 B08064.75;27188 B08064.88;27285 B08064.118;31234 B08064.89;31287 B08064.79;25466 B08064.109;25579 B08064.4;29475 B08064.7;29644 B08064.8;29480 B08064.11;29649 B08064.12;31978 B08064.15;32027 B08064.16;33012 B08064.19;33081 B08064.20;34279 B08064.23;34384 B08064.24;34282 B08064.27;34387 B08064.28;34631 B08064.31;34681 B08064.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06986 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-179333) 33554432, degreeTerms% "06986 1;06990 -1;18598 -1;18821 -1;19709 -1;19885 -1;22875 -1;23159 -1;23407 -1;23476 -1;26263 -1;26417 -1;27173 -1;27279 -1;30698 -1;30743 -1;31234 -1;31287 -1;28759 -1;28903 -1;29475 -1;29644 -1;31580 -1;31622 -1;31978 -1;32027 -1;33733 -1;33824 -1;34279 -1;34384 -1;34517 -1;34589 -1;34631 -1;34681 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06990 B08064.0;18598 B08064.91;18821 B08064.66;19709 B08064.83;19885 B08064.67;22875 B08064.92;23159 B08064.70;23407 B08064.85;23476 B08064.71;26263 B08064.93;26417 B08064.74;27173 B08064.87;27279 B08064.75;30698 B08064.94;30743 B08064.78;31234 B08064.89;31287 B08064.79;28759 B08064.5;28903 B08064.6;29475 B08064.7;29644 B08064.8;31580 B08064.13;31622 B08064.14;31978 B08064.15;32027 B08064.16;33733 B08064.21;33824 B08064.22;34279 B08064.23;34384 B08064.24;34517 B08064.29;34589 B08064.30;34631 B08064.31;34681 B08064.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06986 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-391895) 67108864, degreeTerms% "06986 1;06989 -1;18604 -1;18825 -1;19714 -1;19889 -1;22875 -1;23159 -1;23407 -1;23476 -1;26274 -1;26425 -1;27188 -1;27285 -1;30698 -1;30743 -1;31234 -1;31287 -1;28764 -1;28908 -1;29480 -1;29649 -1;31580 -1;31622 -1;31978 -1;32027 -1;33736 -1;33827 -1;34282 -1;34387 -1;34517 -1;34589 -1;34631 -1;34681 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06989 B08064.0;18604 B08064.110;18825 B08064.114;19714 B08064.84;19889 B08064.69;22875 B08064.92;23159 B08064.70;23407 B08064.85;23476 B08064.71;26274 B08064.96;26425 B08064.116;27188 B08064.88;27285 B08064.118;30698 B08064.94;30743 B08064.78;31234 B08064.89;31287 B08064.79;28764 B08064.9;28908 B08064.10;29480 B08064.11;29649 B08064.12;31580 B08064.13;31622 B08064.14;31978 B08064.15;32027 B08064.16;33736 B08064.25;33827 B08064.26;34282 B08064.27;34387 B08064.28;34517 B08064.29;34589 B08064.30;34631 B08064.31;34681 B08064.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06986 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-463957) 67108864, degreeTerms% "06986 1;06988 -1;22026 -1;22481 -1;24405 -1;24451 -1;26263 -1;26417 -1;27173 -1;27279 -1;26274 -1;26425 -1;27188 -1;27285 -1;30698 -1;30743 -1;31234 -1;31287 -1;32462 -1;32520 -1;33012 -1;33081 -1;33733 -1;33824 -1;34279 -1;34384 -1;33736 -1;33827 -1;34282 -1;34387 -1;34517 -1;34589 -1;34631 -1;34681 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06988 B08064.0;22026 B08064.95;22481 B08064.72;24405 B08064.86;24451 B08064.117;26263 B08064.93;26417 B08064.74;27173 B08064.87;27279 B08064.75;26274 B08064.96;26425 B08064.116;27188 B08064.88;27285 B08064.118;30698 B08064.94;30743 B08064.78;31234 B08064.89;31287 B08064.79;32462 B08064.17;32520 B08064.18;33012 B08064.19;33081 B08064.20;33733 B08064.21;33824 B08064.22;34279 B08064.23;34384 B08064.24;33736 B08064.25;33827 B08064.26;34282 B08064.27;34387 B08064.28;34517 B08064.29;34589 B08064.30;34631 B08064.31;34681 B08064.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06986 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-873149) 33554432, degreeTerms% "06986 1;06987 -1;25118 -1;25303 -1;25466 -1;25579 -1;28759 -1;28903 -1;29475 -1;29644 -1;28764 -1;28908 -1;29480 -1;29649 -1;31580 -1;31622 -1;31978 -1;32027 -1;32462 -1;32520 -1;33012 -1;33081 -1;33733 -1;33824 -1;34279 -1;34384 -1;33736 -1;33827 -1;34282 -1;34387 -1;34517 -1;34589 -1;34631 -1;34681 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06987 B08064.0;25118 B08064.1;25303 B08064.2;25466 B08064.109;25579 B08064.4;28759 B08064.5;28903 B08064.6;29475 B08064.7;29644 B08064.8;28764 B08064.9;28908 B08064.10;29480 B08064.11;29649 B08064.12;31580 B08064.13;31622 B08064.14;31978 B08064.15;32027 B08064.16;32462 B08064.17;32520 B08064.18;33012 B08064.19;33081 B08064.20;33733 B08064.21;33824 B08064.22;34279 B08064.23;34384 B08064.24;33736 B08064.25;33827 B08064.26;34282 B08064.27;34387 B08064.28;34517 B08064.29;34589 B08064.30;34631 B08064.31;34681 B08064.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03471 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1162391) 67108864, degreeTerms% "03471 1;03474 -1;06998 -1;08201 -1;10923 -2;11736 -2;14287 -1;14469 -1;13324 -1;14556 -1;15075 -2;15364 -2;15682 -1;15782 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03474 B08064.33;06998 B08064.49;08201 B08064.34;10923 B08064.50;11736 B08064.36;10923 B08064.51;11736 B08064.38;14287 B08064.52;14469 B08064.40;13324 B08064.53;14556 B08064.42;15075 B08064.54;15364 B08064.44;15075 B08064.55;15364 B08064.46;15682 B08064.56;15782 B08064.119"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03471 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1002497) 67108864, degreeTerms% "03471 1;03478 -1;06914 -1;08201 -1;10829 -2;11736 -2;14213 -1;14469 -1;13142 -1;14556 -1;14959 -2;15364 -2;15612 -1;15782 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03478 B08064.33;06914 B08064.0;08201 B08064.34;10829 B08064.35;11736 B08064.36;10829 B08064.37;11736 B08064.38;14213 B08064.39;14469 B08064.40;13142 B08064.41;14556 B08064.42;14959 B08064.43;15364 B08064.44;14959 B08064.45;15364 B08064.46;15612 B08064.120;15782 B08064.119"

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
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03471 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-54739) 8388608, degreeTerms% "03471 1;03473 -1;09079 -1;10923 -1;10829 -1;11736 -1;13447 -1;14287 -1;14213 -1;14469 -1;13968 -1;15075 -1;14959 -1;15364 -1;15489 -1;15682 -1;15612 -1;15782 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03473 B08064.57;09079 B08064.58;10829 B08064.35;10923 B08064.50;11736 B08064.36;13447 B08064.59;14213 B08064.39;14287 B08064.52;14469 B08064.40;13968 B08064.60;14959 B08064.43;15075 B08064.54;15364 B08064.44;15489 B08064.61;15612 B08064.120;15682 B08064.56;15782 B08064.119"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-54739) 8388608, degreeTerms% "03471 1;03473 -1;09079 -1;10923 -1;10829 -1;11736 -1;13447 -1;14287 -1;14213 -1;14469 -1;13968 -1;15075 -1;14959 -1;15364 -1;15489 -1;15682 -1;15612 -1;15782 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03471 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-263165) 33554432, degreeTerms% "03471 1;03472 -1;12022 -1;13324 -1;13142 -1;14556 -1;13968 -2;15075 -2;14959 -2;15364 -2;15489 -1;15682 -1;15612 -1;15782 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03472 B08064.33;12022 B08064.62;13142 B08064.41;13324 B08064.53;14556 B08064.42;13968 B08064.60;14959 B08064.43;15075 B08064.54;15364 B08064.44;13968 B08064.63;14959 B08064.45;15075 B08064.55;15364 B08064.46;15489 B08064.61;15612 B08064.120;15682 B08064.56;15782 B08064.119"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨767, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06993 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-652793) 67108864, degreeTerms% "06993 1;06998 -1;16670 -1;17448 -1;18827 -2;19891 -2;23162 -1;23478 -1;22472 -1;24448 -1;26419 -2;27281 -2;30744 -1;31288 -1;25304 -1;25580 -1;28909 -2;29650 -2;31623 -1;32028 -1;32521 -1;33082 -1;33828 -2;34388 -2;34590 -1;34682 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06998 B08064.0;16670 B08064.64;17448 B08064.65;18827 B08064.113;19891 B08064.67;18827 B08064.114;19891 B08064.69;23162 B08064.70;23478 B08064.71;22472 B08064.72;24448 B08064.73;26419 B08064.115;27281 B08064.75;26419 B08064.116;27281 B08064.77;30744 B08064.78;31288 B08064.79;25304 B08064.2;25580 B08064.4;28909 B08064.6;29650 B08064.8;28909 B08064.10;29650 B08064.12;31623 B08064.14;32028 B08064.16;32521 B08064.18;33082 B08064.20;33828 B08064.22;34388 B08064.24;33828 B08064.26;34388 B08064.28;34590 B08064.30;34682 B08064.32"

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
  DegreeReuse.fromVerified 4 ⟨767, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06993 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-322135) 33554432, degreeTerms% "06993 1;06997 -1;17268 -1;17448 -1;19720 -2;19891 -2;23414 -1;23478 -1;24396 -1;24448 -1;27181 -2;27281 -2;31235 -1;31288 -1;25473 -1;25580 -1;29481 -2;29650 -2;31979 -1;32028 -1;33013 -1;33082 -1;34283 -2;34388 -2;34632 -1;34682 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06997 B08064.0;17268 B08064.108;17448 B08064.65;19720 B08064.83;19891 B08064.67;19720 B08064.84;19891 B08064.69;23414 B08064.85;23478 B08064.71;24396 B08064.86;24448 B08064.73;27181 B08064.87;27281 B08064.75;27181 B08064.88;27281 B08064.77;31235 B08064.89;31288 B08064.79;25473 B08064.109;25580 B08064.4;29481 B08064.7;29650 B08064.8;29481 B08064.11;29650 B08064.12;31979 B08064.15;32028 B08064.16;33013 B08064.19;33082 B08064.20;34283 B08064.23;34388 B08064.24;34283 B08064.27;34388 B08064.28;34632 B08064.31;34682 B08064.32"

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
  DegreeReuse.fromVerified 4 ⟨767, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06993 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-194223) 67108864, degreeTerms% "06993 1;06996 -1;18611 -1;18827 -1;19720 -1;19891 -1;22878 -1;23162 -1;23414 -1;23478 -1;26276 -1;26419 -1;27181 -1;27281 -1;30699 -1;30744 -1;31235 -1;31288 -1;28765 -1;28909 -1;29481 -1;29650 -1;31581 -1;31623 -1;31979 -1;32028 -1;33737 -1;33828 -1;34283 -1;34388 -1;34518 -1;34590 -1;34632 -1;34682 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06996 B08064.90;18611 B08064.91;18827 B08064.113;19720 B08064.83;19891 B08064.67;22878 B08064.92;23162 B08064.70;23414 B08064.85;23478 B08064.71;26276 B08064.93;26419 B08064.115;27181 B08064.87;27281 B08064.75;30699 B08064.94;30744 B08064.78;31235 B08064.89;31288 B08064.79;28765 B08064.5;28909 B08064.6;29481 B08064.7;29650 B08064.8;31581 B08064.13;31623 B08064.14;31979 B08064.15;32028 B08064.16;33737 B08064.21;33828 B08064.22;34283 B08064.23;34388 B08064.24;34518 B08064.29;34590 B08064.30;34632 B08064.31;34682 B08064.32"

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

noncomputable def row15 : WeightedRow := ⟨mkRat (-194223) 67108864, degreeTerms% "06993 1;06996 -1;18611 -1;18827 -1;19720 -1;19891 -1;22878 -1;23162 -1;23414 -1;23478 -1;26276 -1;26419 -1;27181 -1;27281 -1;30699 -1;30744 -1;31235 -1;31288 -1;28765 -1;28909 -1;29481 -1;29650 -1;31581 -1;31623 -1;31979 -1;32028 -1;33737 -1;33828 -1;34283 -1;34388 -1;34518 -1;34590 -1;34632 -1;34682 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows08176
end
