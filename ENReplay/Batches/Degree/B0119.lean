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
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254
public import ENReplay.Keys.P007
public import ENReplay.Keys.P016
public import ENReplay.Keys.P022

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows07616

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06613 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-624911) 67108864, degreeTerms% "06613 1;06618 -1;16986 -1;17384 -1;19496 -1;19716 -1;19584 -1;19789 -1;23315 -1;23410 -1;24262 -1;24406 -1;26708 -1;26973 -1;27036 -1;27175 -1;31074 -1;31141 -1;24958 -1;25416 -1;27898 -1;29066 -1;29182 -1;29326 -1;31826 -1;31889 -1;32768 -1;32846 -1;33871 -1;33926 -1;33968 -1;34019 -1;34280 -1;34385 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06618 B07488.0;16986 B07488.99;17384 B07488.94;19496 B07488.3;19716 B07488.4;19584 B07488.35;19789 B07488.36;23315 B07488.7;23410 B07488.8;24262 B07488.51;24406 B07488.52;26708 B07488.11;26973 B07488.12;27036 B07488.39;27175 B07488.40;31074 B07488.15;31141 B07488.16;24958 B07488.59;25416 B07488.95;27898 B07488.19;29066 B07488.96;29182 B07488.43;29326 B07488.44;31826 B07488.23;31889 B07488.24;32768 B07488.55;32846 B07488.56;33871 B07488.27;33926 B07488.28;33968 B07488.47;34019 B07488.48;34280 B07488.31;34385 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06613 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-36233) 4194304, degreeTerms% "06613 1;06617 -1;18429 -1;18703 -1;19496 -1;19716 -1;22794 -1;23061 -1;23315 -1;23410 -1;25835 -1;25954 -1;26708 -1;26973 -1;30564 -1;30622 -1;31074 -1;31141 -1;27736 -1;28418 -1;27898 -1;29066 -1;31452 -1;31507 -1;31826 -1;31889 -1;33221 -1;33299 -1;33871 -1;33926 -1;34098 -1;34189 -1;34280 -1;34385 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06617 B07488.0;18429 B07488.1;18703 B07488.115;19496 B07488.3;19716 B07488.4;22794 B07488.5;23061 B07488.6;23315 B07488.7;23410 B07488.8;25835 B07488.9;25954 B07488.116;26708 B07488.11;26973 B07488.12;30564 B07488.13;30622 B07488.14;31074 B07488.15;31141 B07488.16;27736 B07488.17;28418 B07488.18;27898 B07488.19;29066 B07488.96;31452 B07488.21;31507 B07488.22;31826 B07488.23;31889 B07488.24;33221 B07488.25;33299 B07488.26;33871 B07488.27;33926 B07488.28;34098 B07488.29;34189 B07488.30;34280 B07488.31;34385 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06613 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-105303) 16777216, degreeTerms% "06613 1;06616 -1;18542 -1;18776 -1;19584 -1;19789 -1;22794 -1;23061 -1;23315 -1;23410 -1;26195 -1;26361 -1;27036 -1;27175 -1;30564 -1;30622 -1;31074 -1;31141 -1;28512 -1;28633 -1;29182 -1;29326 -1;31452 -1;31507 -1;31826 -1;31889 -1;33430 -1;33508 -1;33968 -1;34019 -1;34098 -1;34189 -1;34280 -1;34385 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06616 B07488.0;18542 B07488.33;18776 B07488.34;19584 B07488.35;19789 B07488.36;22794 B07488.5;23061 B07488.6;23315 B07488.7;23410 B07488.8;26195 B07488.37;26361 B07488.38;27036 B07488.39;27175 B07488.40;30564 B07488.13;30622 B07488.14;31074 B07488.15;31141 B07488.16;28512 B07488.41;28633 B07488.42;29182 B07488.43;29326 B07488.44;31452 B07488.21;31507 B07488.22;31826 B07488.23;31889 B07488.24;33430 B07488.45;33508 B07488.46;33968 B07488.47;34019 B07488.48;34098 B07488.29;34189 B07488.30;34280 B07488.31;34385 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06613 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (11503) 4194304, degreeTerms% "06613 1;06615 -1;21900 -1;22323 -1;24262 -1;24406 -1;25835 -1;25954 -1;26708 -1;26973 -1;26195 -1;26361 -1;27036 -1;27175 -1;30564 -1;30622 -1;31074 -1;31141 -1;32259 -1;32325 -1;32768 -1;32846 -1;33221 -1;33299 -1;33871 -1;33926 -1;33430 -1;33508 -1;33968 -1;34019 -1;34098 -1;34189 -1;34280 -1;34385 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06615 B07488.0;21900 B07488.49;22323 B07488.50;24262 B07488.51;24406 B07488.52;25835 B07488.9;25954 B07488.116;26708 B07488.11;26973 B07488.12;26195 B07488.37;26361 B07488.38;27036 B07488.39;27175 B07488.40;30564 B07488.13;30622 B07488.14;31074 B07488.15;31141 B07488.16;32259 B07488.53;32325 B07488.54;32768 B07488.55;32846 B07488.56;33221 B07488.25;33299 B07488.26;33871 B07488.27;33926 B07488.28;33430 B07488.45;33508 B07488.46;33968 B07488.47;34019 B07488.48;34098 B07488.29;34189 B07488.30;34280 B07488.31;34385 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06613 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (11583) 2097152, degreeTerms% "06613 1;06614 -1;24728 -1;25228 -1;24958 -1;25416 -1;27736 -1;28418 -1;27898 -1;29066 -1;28512 -1;28633 -1;29182 -1;29326 -1;31452 -1;31507 -1;31826 -1;31889 -1;32259 -1;32325 -1;32768 -1;32846 -1;33221 -1;33299 -1;33871 -1;33926 -1;33430 -1;33508 -1;33968 -1;34019 -1;34098 -1;34189 -1;34280 -1;34385 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06614 B07488.0;24728 B07488.57;25228 B07488.58;24958 B07488.59;25416 B07488.95;27736 B07488.17;28418 B07488.18;27898 B07488.19;29066 B07488.96;28512 B07488.41;28633 B07488.42;29182 B07488.43;29326 B07488.44;31452 B07488.21;31507 B07488.22;31826 B07488.23;31889 B07488.24;32259 B07488.53;32325 B07488.54;32768 B07488.55;32846 B07488.56;33221 B07488.25;33299 B07488.26;33871 B07488.27;33926 B07488.28;33430 B07488.45;33508 B07488.46;33968 B07488.47;34019 B07488.48;34098 B07488.29;34189 B07488.30;34280 B07488.31;34385 B07488.32"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02949 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-536039) 16777216, degreeTerms% "02949 1;02952 -1;06626 -1;07960 -1;10257 -1;10835 -1;10641 -1;11318 -1;13734 -1;14181 -1;12682 -1;13250 -1;13733 -1;14180 -1;14739 -1;14972 -1;15206 -1;15368 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02952 B07488.61;06626 B07488.62;07960 B07488.63;10257 B07488.102;10835 B07488.65;12682 B07488.66;13250 B07488.67;13733 B07488.103;14180 B07488.119;10641 B07488.70;11318 B07488.71;13734 B07488.72;14181 B07488.73;14739 B07488.74;14972 B07488.109;15206 B07488.76;15368 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02949 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-334617) 33554432, degreeTerms% "02949 1;02956 -1;05750 -1;07960 -1;07959 -1;10835 -1;10074 -1;11318 -1;13251 -1;14181 -1;10073 -1;13250 -1;11316 -1;14180 -1;14607 -1;14972 -1;14969 -1;15368 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02956 B07488.61;05750 B07488.78;07959 B07488.79;07960 B07488.63;10835 B07488.65;10073 B07488.106;11316 B07488.120;13250 B07488.67;14180 B07488.119;10074 B07488.107;13251 B07488.83;11318 B07488.71;14181 B07488.73;14607 B07488.108;14969 B07488.85;14972 B07488.109;15368 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02949 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2354857) 67108864, degreeTerms% "02949 1;02953 -1;06624 -1;10257 -1;07959 -1;10835 -1;12683 -1;13734 -1;13251 -1;14181 -1;10638 -1;13733 -1;11316 -1;14180 -1;14736 -1;15206 -1;14969 -1;15368 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02953 B07488.114;06624 B07488.86;07959 B07488.79;10257 B07488.102;10835 B07488.65;10638 B07488.87;11316 B07488.120;13733 B07488.103;14180 B07488.119;12683 B07488.88;13251 B07488.83;13734 B07488.72;14181 B07488.73;14736 B07488.105;14969 B07488.85;15206 B07488.76;15368 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02949 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1825189) 67108864, degreeTerms% "02949 1;02950 -1;08695 -1;10641 -1;10074 -1;11318 -1;12683 -1;13734 -1;13251 -1;14181 -1;13481 -1;14739 -1;14607 -1;14972 -1;14736 -1;15206 -1;14969 -1;15368 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02950 B07488.61;08695 B07488.90;10074 B07488.107;12683 B07488.88;13251 B07488.83;10641 B07488.70;11318 B07488.71;13734 B07488.72;14181 B07488.73;13481 B07488.91;14607 B07488.108;14736 B07488.105;14969 B07488.85;14739 B07488.74;14972 B07488.109;15206 B07488.76;15368 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02949 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-168615) 67108864, degreeTerms% "02949 1;02951 -1;08694 -1;12682 -1;10073 -1;13250 -1;10638 -1;13733 -1;11316 -1;14180 -1;13481 -1;14739 -1;14607 -1;14972 -1;14736 -1;15206 -1;14969 -1;15368 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02951 B07488.61;08694 B07488.92;10073 B07488.106;10638 B07488.87;11316 B07488.120;12682 B07488.66;13250 B07488.67;13733 B07488.103;14180 B07488.119;13481 B07488.91;14607 B07488.108;14736 B07488.105;14969 B07488.85;14739 B07488.74;14972 B07488.109;15206 B07488.76;15368 B07488.77"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06620 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1708195) 67108864, degreeTerms% "06620 1;06626 -1;16611 -1;17385 -1;18704 -1;19717 -1;18778 -1;19791 -1;23062 -1;23411 -1;22314 -1;24403 -1;25950 -1;26969 -1;26362 -1;27177 -1;30623 -1;31142 -1;25229 -1;25417 -1;28419 -1;29067 -1;28635 -1;29328 -1;31508 -1;31890 -1;32326 -1;32847 -1;33300 -1;33927 -1;33510 -1;34021 -1;34190 -1;34386 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06626 B07488.0;16611 B07488.93;17385 B07488.94;18704 B07488.115;19717 B07488.4;18778 B07488.34;19791 B07488.36;23062 B07488.6;23411 B07488.8;22314 B07488.50;24403 B07488.52;25950 B07488.116;26969 B07488.12;26362 B07488.38;27177 B07488.40;30623 B07488.14;31142 B07488.16;25229 B07488.58;25417 B07488.95;28419 B07488.18;29067 B07488.96;28635 B07488.42;29328 B07488.44;31508 B07488.22;31890 B07488.24;32326 B07488.54;32847 B07488.56;33300 B07488.26;33927 B07488.28;33510 B07488.46;34021 B07488.48;34190 B07488.30;34386 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06620 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (422501) 67108864, degreeTerms% "06620 1;06625 -1;16987 -1;17385 -1;19498 -1;19717 -1;19587 -1;19791 -1;23317 -1;23411 -1;24258 -1;24403 -1;26704 -1;26969 -1;27038 -1;27177 -1;31075 -1;31142 -1;24959 -1;25417 -1;27899 -1;29067 -1;29184 -1;29328 -1;31827 -1;31890 -1;32769 -1;32847 -1;33872 -1;33927 -1;33970 -1;34021 -1;34281 -1;34386 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06625 B07488.0;16987 B07488.99;17385 B07488.94;19498 B07488.3;19717 B07488.4;19587 B07488.35;19791 B07488.36;23317 B07488.7;23411 B07488.8;24258 B07488.51;24403 B07488.52;26704 B07488.11;26969 B07488.12;27038 B07488.39;27177 B07488.40;31075 B07488.15;31142 B07488.16;24959 B07488.59;25417 B07488.95;27899 B07488.19;29067 B07488.96;29184 B07488.43;29328 B07488.44;31827 B07488.23;31890 B07488.24;32769 B07488.55;32847 B07488.56;33872 B07488.27;33927 B07488.28;33970 B07488.47;34021 B07488.48;34281 B07488.31;34386 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06620 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-721857) 33554432, degreeTerms% "06620 1;06624 -1;18430 -1;18704 -1;19498 -1;19717 -1;22795 -1;23062 -1;23317 -1;23411 -1;25833 -1;25950 -1;26704 -1;26969 -1;30565 -1;30623 -1;31075 -1;31142 -1;27737 -1;28419 -1;27899 -1;29067 -1;31453 -1;31508 -1;31827 -1;31890 -1;33222 -1;33300 -1;33872 -1;33927 -1;34099 -1;34190 -1;34281 -1;34386 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06624 B07488.0;18430 B07488.1;18704 B07488.115;19498 B07488.3;19717 B07488.4;22795 B07488.5;23062 B07488.6;23317 B07488.7;23411 B07488.8;25833 B07488.9;25950 B07488.116;26704 B07488.11;26969 B07488.12;30565 B07488.13;30623 B07488.14;31075 B07488.15;31142 B07488.16;27737 B07488.17;28419 B07488.18;27899 B07488.19;29067 B07488.96;31453 B07488.21;31508 B07488.22;31827 B07488.23;31890 B07488.24;33222 B07488.25;33300 B07488.26;33872 B07488.27;33927 B07488.28;34099 B07488.29;34190 B07488.30;34281 B07488.31;34386 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06620 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-170121) 8388608, degreeTerms% "06620 1;06623 -1;18546 -1;18778 -1;19587 -1;19791 -1;22795 -1;23062 -1;23317 -1;23411 -1;26198 -1;26362 -1;27038 -1;27177 -1;30565 -1;30623 -1;31075 -1;31142 -1;28514 -1;28635 -1;29184 -1;29328 -1;31453 -1;31508 -1;31827 -1;31890 -1;33432 -1;33510 -1;33970 -1;34021 -1;34099 -1;34190 -1;34281 -1;34386 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06623 B07488.0;18546 B07488.33;18778 B07488.34;19587 B07488.35;19791 B07488.36;22795 B07488.5;23062 B07488.6;23317 B07488.7;23411 B07488.8;26198 B07488.37;26362 B07488.38;27038 B07488.39;27177 B07488.40;30565 B07488.13;30623 B07488.14;31075 B07488.15;31142 B07488.16;28514 B07488.41;28635 B07488.42;29184 B07488.43;29328 B07488.44;31453 B07488.21;31508 B07488.22;31827 B07488.23;31890 B07488.24;33432 B07488.45;33510 B07488.46;33970 B07488.47;34021 B07488.48;34099 B07488.29;34190 B07488.30;34281 B07488.31;34386 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06620 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (595473) 67108864, degreeTerms% "06620 1;06622 -1;21891 -1;22314 -1;24258 -1;24403 -1;25833 -1;25950 -1;26704 -1;26969 -1;26198 -1;26362 -1;27038 -1;27177 -1;30565 -1;30623 -1;31075 -1;31142 -1;32260 -1;32326 -1;32769 -1;32847 -1;33222 -1;33300 -1;33872 -1;33927 -1;33432 -1;33510 -1;33970 -1;34021 -1;34099 -1;34190 -1;34281 -1;34386 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06622 B07488.0;21891 B07488.49;22314 B07488.50;24258 B07488.51;24403 B07488.52;25833 B07488.9;25950 B07488.116;26704 B07488.11;26969 B07488.12;26198 B07488.37;26362 B07488.38;27038 B07488.39;27177 B07488.40;30565 B07488.13;30623 B07488.14;31075 B07488.15;31142 B07488.16;32260 B07488.53;32326 B07488.54;32769 B07488.55;32847 B07488.56;33222 B07488.25;33300 B07488.26;33872 B07488.27;33927 B07488.28;33432 B07488.45;33510 B07488.46;33970 B07488.47;34021 B07488.48;34099 B07488.29;34190 B07488.30;34281 B07488.31;34386 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06620 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (550689) 67108864, degreeTerms% "06620 1;06621 -1;24729 -1;25229 -1;24959 -1;25417 -1;27737 -1;28419 -1;27899 -1;29067 -1;28514 -1;28635 -1;29184 -1;29328 -1;31453 -1;31508 -1;31827 -1;31890 -1;32260 -1;32326 -1;32769 -1;32847 -1;33222 -1;33300 -1;33872 -1;33927 -1;33432 -1;33510 -1;33970 -1;34021 -1;34099 -1;34190 -1;34281 -1;34386 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06621 B07488.0;24729 B07488.57;25229 B07488.58;24959 B07488.59;25417 B07488.95;27737 B07488.17;28419 B07488.18;27899 B07488.19;29067 B07488.96;28514 B07488.41;28635 B07488.42;29184 B07488.43;29328 B07488.44;31453 B07488.21;31508 B07488.22;31827 B07488.23;31890 B07488.24;32260 B07488.53;32326 B07488.54;32769 B07488.55;32847 B07488.56;33222 B07488.25;33300 B07488.26;33872 B07488.27;33927 B07488.28;33432 B07488.45;33510 B07488.46;33970 B07488.47;34021 B07488.48;34099 B07488.29;34190 B07488.30;34281 B07488.31;34386 B07488.32"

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

end EN.Certificate.ReplayDegreeRows.Rows07616
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07632

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03010 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-685135) 33554432, degreeTerms% "03010 1;03014 -1;06633 -1;07979 -1;10275 -1;10870 -1;10648 -1;11338 -1;13760 -1;14207 -1;12721 -1;13303 -1;13779 -1;14225 -1;14778 -1;15014 -1;15237 -1;15399 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03014 B07488.61;06633 B07488.86;07979 B07488.79;10275 B07488.102;10870 B07488.65;10648 B07488.87;11338 B07488.81;13760 B07488.103;14207 B07488.69;12721 B07488.88;13303 B07488.83;13779 B07488.72;14225 B07488.125;14778 B07488.105;15014 B07488.85;15237 B07488.76;15399 B07488.77"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03010 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-101575) 16777216, degreeTerms% "03010 1;03019 -1;05778 -1;07979 -1;08005 -1;10870 -1;10088 -1;11338 -1;13272 -1;14207 -1;10174 -1;13303 -1;11410 -1;14225 -1;14618 -1;15014 -1;15035 -1;15399 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03019 B07488.61;05778 B07488.78;07979 B07488.79;08005 B07488.63;10870 B07488.65;10088 B07488.106;11338 B07488.81;13272 B07488.67;14207 B07488.69;10174 B07488.107;13303 B07488.83;11410 B07488.126;14225 B07488.125;14618 B07488.108;15014 B07488.85;15035 B07488.109;15399 B07488.77"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03010 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1137231) 67108864, degreeTerms% "03010 1;03013 -1;06540 -1;10275 -1;08005 -1;10870 -1;12617 -1;13760 -1;13272 -1;14207 -1;10603 -1;13779 -1;11410 -1;14225 -1;14795 -1;15237 -1;15035 -1;15399 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03013 B07488.61;06540 B07488.62;08005 B07488.63;10275 B07488.102;10870 B07488.65;12617 B07488.110;13272 B07488.67;13760 B07488.103;14207 B07488.69;10603 B07488.70;11410 B07488.126;13779 B07488.72;14225 B07488.125;14795 B07488.111;15035 B07488.109;15237 B07488.76;15399 B07488.77"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03010 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1147539) 67108864, degreeTerms% "03010 1;03012 -1;08667 -1;10648 -1;10088 -1;11338 -1;12617 -1;13760 -1;13272 -1;14207 -1;13468 -1;14778 -1;14618 -1;15014 -1;14795 -1;15237 -1;15035 -1;15399 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03012 B07488.61;08667 B07488.92;10088 B07488.106;10648 B07488.87;11338 B07488.81;12617 B07488.110;13272 B07488.67;13760 B07488.103;14207 B07488.69;13468 B07488.91;14618 B07488.108;14778 B07488.105;15014 B07488.85;14795 B07488.111;15035 B07488.109;15237 B07488.76;15399 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03010 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-498813) 16777216, degreeTerms% "03010 1;03011 -1;08883 -1;12721 -1;10174 -1;13303 -1;10603 -1;13779 -1;11410 -1;14225 -1;13468 -1;14778 -1;14618 -1;15014 -1;14795 -1;15237 -1;15035 -1;15399 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03011 B07488.61;08883 B07488.90;10174 B07488.107;12721 B07488.88;13303 B07488.83;10603 B07488.70;11410 B07488.126;13779 B07488.72;14225 B07488.125;13468 B07488.91;14618 B07488.108;14778 B07488.105;15014 B07488.85;14795 B07488.111;15035 B07488.109;15237 B07488.76;15399 B07488.77"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06627 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-282631) 8388608, degreeTerms% "06627 1;06633 -1;16612 -1;17386 -1;18705 -1;19719 -1;18779 -1;19792 -1;23063 -1;23413 -1;22324 -1;24407 -1;25955 -1;26975 -1;26365 -1;27180 -1;30626 -1;31145 -1;25231 -1;25420 -1;28422 -1;29071 -1;28638 -1;29331 -1;31511 -1;31893 -1;32327 -1;32848 -1;33301 -1;33928 -1;33511 -1;34022 -1;34191 -1;34387 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06633 B07488.0;16612 B07488.93;17386 B07488.94;18705 B07488.115;19719 B07488.4;18779 B07488.34;19792 B07488.36;23063 B07488.6;23413 B07488.8;22324 B07488.50;24407 B07488.52;25955 B07488.116;26975 B07488.12;26365 B07488.38;27180 B07488.40;30626 B07488.14;31145 B07488.16;25231 B07488.58;25420 B07488.95;28422 B07488.18;29071 B07488.96;28638 B07488.42;29331 B07488.44;31511 B07488.22;31893 B07488.24;32327 B07488.54;32848 B07488.56;33301 B07488.26;33928 B07488.28;33511 B07488.46;34022 B07488.48;34191 B07488.30;34387 B07488.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06627 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-501629) 67108864, degreeTerms% "06627 1;06632 -1;16992 -1;17386 -1;19499 -1;19719 -1;19588 -1;19792 -1;23318 -1;23413 -1;24265 -1;24407 -1;26710 -1;26975 -1;27041 -1;27180 -1;31079 -1;31145 -1;24963 -1;25420 -1;27904 -1;29071 -1;29187 -1;29331 -1;31831 -1;31893 -1;32770 -1;32848 -1;33873 -1;33928 -1;33971 -1;34022 -1;34282 -1;34387 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06632 B07488.0;16992 B07488.99;17386 B07488.94;19499 B07488.3;19719 B07488.4;19588 B07488.35;19792 B07488.36;23318 B07488.7;23413 B07488.8;24265 B07488.51;24407 B07488.52;26710 B07488.11;26975 B07488.12;27041 B07488.39;27180 B07488.40;31079 B07488.15;31145 B07488.16;24963 B07488.59;25420 B07488.95;27904 B07488.19;29071 B07488.96;29187 B07488.43;29331 B07488.44;31831 B07488.23;31893 B07488.24;32770 B07488.55;32848 B07488.56;33873 B07488.27;33928 B07488.28;33971 B07488.47;34022 B07488.48;34282 B07488.31;34387 B07488.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06627 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-648931) 16777216, degreeTerms% "06627 1;06631 -1;18424 -1;18705 -1;19499 -1;19719 -1;22796 -1;23063 -1;23318 -1;23413 -1;25830 -1;25955 -1;26710 -1;26975 -1;30569 -1;30626 -1;31079 -1;31145 -1;27742 -1;28422 -1;27904 -1;29071 -1;31457 -1;31511 -1;31831 -1;31893 -1;33223 -1;33301 -1;33873 -1;33928 -1;34100 -1;34191 -1;34282 -1;34387 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06631 B07488.0;18424 B07488.100;18705 B07488.115;19499 B07488.3;19719 B07488.4;22796 B07488.5;23063 B07488.6;23318 B07488.7;23413 B07488.8;25830 B07488.9;25955 B07488.116;26710 B07488.11;26975 B07488.12;30569 B07488.13;30626 B07488.14;31079 B07488.15;31145 B07488.16;27742 B07488.17;28422 B07488.18;27904 B07488.19;29071 B07488.96;31457 B07488.21;31511 B07488.22;31831 B07488.23;31893 B07488.24;33223 B07488.25;33301 B07488.26;33873 B07488.27;33928 B07488.28;34100 B07488.29;34191 B07488.30;34282 B07488.31;34387 B07488.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06627 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-131091) 8388608, degreeTerms% "06627 1;06630 -1;18543 -1;18779 -1;19588 -1;19792 -1;22796 -1;23063 -1;23318 -1;23413 -1;26197 -1;26365 -1;27041 -1;27180 -1;30569 -1;30626 -1;31079 -1;31145 -1;28517 -1;28638 -1;29187 -1;29331 -1;31457 -1;31511 -1;31831 -1;31893 -1;33433 -1;33511 -1;33971 -1;34022 -1;34100 -1;34191 -1;34282 -1;34387 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06630 B07488.0;18543 B07488.33;18779 B07488.34;19588 B07488.35;19792 B07488.36;22796 B07488.5;23063 B07488.6;23318 B07488.7;23413 B07488.8;26197 B07488.37;26365 B07488.38;27041 B07488.39;27180 B07488.40;30569 B07488.13;30626 B07488.14;31079 B07488.15;31145 B07488.16;28517 B07488.41;28638 B07488.42;29187 B07488.43;29331 B07488.44;31457 B07488.21;31511 B07488.22;31831 B07488.23;31893 B07488.24;33433 B07488.45;33511 B07488.46;33971 B07488.47;34022 B07488.48;34100 B07488.29;34191 B07488.30;34282 B07488.31;34387 B07488.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06627 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-230123) 67108864, degreeTerms% "06627 1;06629 -1;21901 -1;22324 -1;24265 -1;24407 -1;25830 -1;25955 -1;26710 -1;26975 -1;26197 -1;26365 -1;27041 -1;27180 -1;30569 -1;30626 -1;31079 -1;31145 -1;32261 -1;32327 -1;32770 -1;32848 -1;33223 -1;33301 -1;33873 -1;33928 -1;33433 -1;33511 -1;33971 -1;34022 -1;34100 -1;34191 -1;34282 -1;34387 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06629 B07488.0;21901 B07488.49;22324 B07488.50;24265 B07488.51;24407 B07488.52;25830 B07488.9;25955 B07488.116;26710 B07488.11;26975 B07488.12;26197 B07488.37;26365 B07488.38;27041 B07488.39;27180 B07488.40;30569 B07488.13;30626 B07488.14;31079 B07488.15;31145 B07488.16;32261 B07488.53;32327 B07488.54;32770 B07488.55;32848 B07488.56;33223 B07488.25;33301 B07488.26;33873 B07488.27;33928 B07488.28;33433 B07488.45;33511 B07488.46;33971 B07488.47;34022 B07488.48;34100 B07488.29;34191 B07488.30;34282 B07488.31;34387 B07488.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06627 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-370739) 67108864, degreeTerms% "06627 1;06628 -1;24734 -1;25231 -1;24963 -1;25420 -1;27742 -1;28422 -1;27904 -1;29071 -1;28517 -1;28638 -1;29187 -1;29331 -1;31457 -1;31511 -1;31831 -1;31893 -1;32261 -1;32327 -1;32770 -1;32848 -1;33223 -1;33301 -1;33873 -1;33928 -1;33433 -1;33511 -1;33971 -1;34022 -1;34100 -1;34191 -1;34282 -1;34387 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06628 B07488.0;24734 B07488.57;25231 B07488.58;24963 B07488.59;25420 B07488.95;27742 B07488.17;28422 B07488.18;27904 B07488.19;29071 B07488.96;28517 B07488.41;28638 B07488.42;29187 B07488.43;29331 B07488.44;31457 B07488.21;31511 B07488.22;31831 B07488.23;31893 B07488.24;32261 B07488.53;32327 B07488.54;32770 B07488.55;32848 B07488.56;33223 B07488.25;33301 B07488.26;33873 B07488.27;33928 B07488.28;33433 B07488.45;33511 B07488.46;33971 B07488.47;34022 B07488.48;34100 B07488.29;34191 B07488.30;34282 B07488.31;34387 B07488.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02930 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-82403) 33554432, degreeTerms% "02930 1;02933 -1;06640 -1;07986 -1;10251 -1;10829 -1;10690 -1;11399 -1;13774 -1;14213 -1;12675 -1;13237 -1;13726 -1;14174 -1;14831 -1;15019 -1;15200 -1;15362 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02933 B07488.61;06640 B07488.62;07986 B07488.63;10251 B07488.102;10829 B07488.65;12675 B07488.66;13237 B07488.67;13726 B07488.103;14174 B07488.119;10690 B07488.70;11399 B07488.71;13774 B07488.72;14213 B07488.73;14831 B07488.74;15019 B07488.75;15200 B07488.76;15362 B07488.77"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02930 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-197093) 67108864, degreeTerms% "02930 1;02942 -1;05744 -1;07986 -1;07952 -1;10829 -1;10142 -1;11399 -1;13292 -1;14213 -1;10054 -1;13237 -1;11303 -1;14174 -1;14601 -1;15019 -1;14957 -1;15362 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02942 B07488.61;05744 B07488.78;07952 B07488.79;07986 B07488.63;10829 B07488.65;10054 B07488.106;11303 B07488.120;13237 B07488.67;14174 B07488.119;10142 B07488.107;13292 B07488.83;11399 B07488.71;14213 B07488.73;14601 B07488.124;14957 B07488.85;15019 B07488.75;15362 B07488.77"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02930 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-710579) 67108864, degreeTerms% "02930 1;02937 -1;06617 -1;10251 -1;07952 -1;10829 -1;12715 -1;13774 -1;13292 -1;14213 -1;10624 -1;13726 -1;11303 -1;14174 -1;14722 -1;15200 -1;14957 -1;15362 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02937 B07488.61;06617 B07488.86;07952 B07488.79;10251 B07488.102;10829 B07488.65;10624 B07488.87;11303 B07488.120;13726 B07488.103;14174 B07488.119;12715 B07488.88;13292 B07488.83;13774 B07488.72;14213 B07488.73;14722 B07488.105;14957 B07488.85;15200 B07488.76;15362 B07488.77"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02930 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-37159) 4194304, degreeTerms% "02930 1;02931 -1;08870 -1;10690 -1;10142 -1;11399 -1;12715 -1;13774 -1;13292 -1;14213 -1;13460 -1;14831 -1;14601 -1;15019 -1;14722 -1;15200 -1;14957 -1;15362 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02931 B07488.61;08870 B07488.90;10142 B07488.107;12715 B07488.88;13292 B07488.83;10690 B07488.70;11399 B07488.71;13774 B07488.72;14213 B07488.73;13460 B07488.91;14601 B07488.124;14722 B07488.105;14957 B07488.85;14831 B07488.74;15019 B07488.75;15200 B07488.76;15362 B07488.77"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02930 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-227013) 33554432, degreeTerms% "02930 1;02932 -1;08659 -1;12675 -1;10054 -1;13237 -1;10624 -1;13726 -1;11303 -1;14174 -1;13460 -1;14831 -1;14601 -1;15019 -1;14722 -1;15200 -1;14957 -1;15362 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02932 B07488.61;08659 B07488.92;10054 B07488.106;10624 B07488.87;11303 B07488.120;12675 B07488.66;13237 B07488.67;13726 B07488.103;14174 B07488.119;13460 B07488.91;14601 B07488.124;14722 B07488.105;14957 B07488.85;14831 B07488.74;15019 B07488.75;15200 B07488.76;15362 B07488.77"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07632
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07648

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06634 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-628647) 67108864, degreeTerms% "06634 1;06640 -1;16613 -1;17387 -1;18707 -1;19720 -1;18785 -1;19798 -1;23066 -1;23414 -1;22311 -1;24401 -1;25949 -1;26968 -1;26367 -1;27186 -1;30627 -1;31146 -1;25232 -1;25422 -1;28423 -1;29073 -1;28644 -1;29337 -1;31512 -1;31894 -1;32328 -1;32849 -1;33302 -1;33929 -1;33515 -1;34023 -1;34192 -1;34388 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06640 B07488.0;16613 B07488.93;17387 B07488.94;18707 B07488.115;19720 B07488.4;18785 B07488.34;19798 B07488.36;23066 B07488.6;23414 B07488.8;22311 B07488.50;24401 B07488.52;25949 B07488.116;26968 B07488.12;26367 B07488.38;27186 B07488.40;30627 B07488.14;31146 B07488.16;25232 B07488.58;25422 B07488.95;28423 B07488.18;29073 B07488.96;28644 B07488.42;29337 B07488.44;31512 B07488.22;31894 B07488.24;32328 B07488.54;32849 B07488.56;33302 B07488.26;33929 B07488.28;33515 B07488.46;34023 B07488.48;34192 B07488.30;34388 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06634 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-853219) 67108864, degreeTerms% "06634 1;06639 -1;16993 -1;17387 -1;19501 -1;19720 -1;19599 -1;19798 -1;23321 -1;23414 -1;24256 -1;24401 -1;26703 -1;26968 -1;27043 -1;27186 -1;31080 -1;31146 -1;24965 -1;25422 -1;27906 -1;29073 -1;29193 -1;29337 -1;31832 -1;31894 -1;32771 -1;32849 -1;33874 -1;33929 -1;33972 -1;34023 -1;34283 -1;34388 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06639 B07488.0;16993 B07488.99;17387 B07488.94;19501 B07488.3;19720 B07488.4;19599 B07488.35;19798 B07488.36;23321 B07488.7;23414 B07488.8;24256 B07488.51;24401 B07488.52;26703 B07488.11;26968 B07488.12;27043 B07488.39;27186 B07488.40;31080 B07488.15;31146 B07488.16;24965 B07488.59;25422 B07488.95;27906 B07488.19;29073 B07488.96;29193 B07488.43;29337 B07488.44;31832 B07488.23;31894 B07488.24;32771 B07488.55;32849 B07488.56;33874 B07488.27;33929 B07488.28;33972 B07488.47;34023 B07488.48;34283 B07488.31;34388 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06634 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-630655) 33554432, degreeTerms% "06634 1;06638 -1;18429 -1;18707 -1;19501 -1;19720 -1;22799 -1;23066 -1;23321 -1;23414 -1;25832 -1;25949 -1;26703 -1;26968 -1;30570 -1;30627 -1;31080 -1;31146 -1;27736 -1;28423 -1;27906 -1;29073 -1;31458 -1;31512 -1;31832 -1;31894 -1;33224 -1;33302 -1;33874 -1;33929 -1;34101 -1;34192 -1;34283 -1;34388 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06638 B07488.0;18429 B07488.100;18707 B07488.115;19501 B07488.3;19720 B07488.4;22799 B07488.5;23066 B07488.6;23321 B07488.7;23414 B07488.8;25832 B07488.9;25949 B07488.116;26703 B07488.11;26968 B07488.12;30570 B07488.13;30627 B07488.14;31080 B07488.15;31146 B07488.16;27736 B07488.101;28423 B07488.18;27906 B07488.19;29073 B07488.96;31458 B07488.21;31512 B07488.22;31832 B07488.23;31894 B07488.24;33224 B07488.25;33302 B07488.26;33874 B07488.27;33929 B07488.28;34101 B07488.29;34192 B07488.30;34283 B07488.31;34388 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06634 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-104531) 4194304, degreeTerms% "06634 1;06637 -1;18556 -1;18785 -1;19599 -1;19798 -1;22799 -1;23066 -1;23321 -1;23414 -1;26210 -1;26367 -1;27043 -1;27186 -1;30570 -1;30627 -1;31080 -1;31146 -1;28523 -1;28644 -1;29193 -1;29337 -1;31458 -1;31512 -1;31832 -1;31894 -1;33437 -1;33515 -1;33972 -1;34023 -1;34101 -1;34192 -1;34283 -1;34388 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06637 B07488.0;18556 B07488.33;18785 B07488.34;19599 B07488.35;19798 B07488.36;22799 B07488.5;23066 B07488.6;23321 B07488.7;23414 B07488.8;26210 B07488.37;26367 B07488.38;27043 B07488.39;27186 B07488.40;30570 B07488.13;30627 B07488.14;31080 B07488.15;31146 B07488.16;28523 B07488.41;28644 B07488.42;29193 B07488.43;29337 B07488.44;31458 B07488.21;31512 B07488.22;31832 B07488.23;31894 B07488.24;33437 B07488.45;33515 B07488.46;33972 B07488.47;34023 B07488.48;34101 B07488.29;34192 B07488.30;34283 B07488.31;34388 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06634 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-720597) 67108864, degreeTerms% "06634 1;06636 -1;21888 -1;22311 -1;24256 -1;24401 -1;25832 -1;25949 -1;26703 -1;26968 -1;26210 -1;26367 -1;27043 -1;27186 -1;30570 -1;30627 -1;31080 -1;31146 -1;32262 -1;32328 -1;32771 -1;32849 -1;33224 -1;33302 -1;33874 -1;33929 -1;33437 -1;33515 -1;33972 -1;34023 -1;34101 -1;34192 -1;34283 -1;34388 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06636 B07488.0;21888 B07488.49;22311 B07488.50;24256 B07488.51;24401 B07488.52;25832 B07488.9;25949 B07488.116;26703 B07488.11;26968 B07488.12;26210 B07488.37;26367 B07488.38;27043 B07488.39;27186 B07488.40;30570 B07488.13;30627 B07488.14;31080 B07488.15;31146 B07488.16;32262 B07488.53;32328 B07488.54;32771 B07488.55;32849 B07488.56;33224 B07488.25;33302 B07488.26;33874 B07488.27;33929 B07488.28;33437 B07488.45;33515 B07488.46;33972 B07488.47;34023 B07488.48;34101 B07488.29;34192 B07488.30;34283 B07488.31;34388 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06634 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-645781) 33554432, degreeTerms% "06634 1;06635 -1;24735 -1;25232 -1;24965 -1;25422 -1;27736 -1;28423 -1;27906 -1;29073 -1;28523 -1;28644 -1;29193 -1;29337 -1;31458 -1;31512 -1;31832 -1;31894 -1;32262 -1;32328 -1;32771 -1;32849 -1;33224 -1;33302 -1;33874 -1;33929 -1;33437 -1;33515 -1;33972 -1;34023 -1;34101 -1;34192 -1;34283 -1;34388 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06635 B07488.0;24735 B07488.57;25232 B07488.58;24965 B07488.59;25422 B07488.95;27736 B07488.101;28423 B07488.18;27906 B07488.19;29073 B07488.96;28523 B07488.41;28644 B07488.42;29193 B07488.43;29337 B07488.44;31458 B07488.21;31512 B07488.22;31832 B07488.23;31894 B07488.24;32262 B07488.53;32328 B07488.54;32771 B07488.55;32849 B07488.56;33224 B07488.25;33302 B07488.26;33874 B07488.27;33929 B07488.28;33437 B07488.45;33515 B07488.46;33972 B07488.47;34023 B07488.48;34101 B07488.29;34192 B07488.30;34283 B07488.31;34388 B07488.32"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02985 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3881073) 67108864, degreeTerms% "02985 1;02988 -1;06647 -1;08020 -1;10268 -1;10855 -1;10697 -1;11419 -1;13793 -1;14239 -1;12693 -1;13264 -1;13745 -1;14193 -1;14856 -1;15043 -1;15229 -1;15391 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02988 B07488.61;06647 B07488.62;08020 B07488.63;10268 B07488.102;10855 B07488.65;12693 B07488.66;13264 B07488.67;13745 B07488.103;14193 B07488.119;10697 B07488.70;11419 B07488.71;13793 B07488.72;14239 B07488.73;14856 B07488.74;15043 B07488.75;15229 B07488.76;15391 B07488.77"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02985 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-261731) 67108864, degreeTerms% "02985 1;02997 -1;05770 -1;08020 -1;07972 -1;10855 -1;10154 -1;11419 -1;13311 -1;14239 -1;10108 -1;13264 -1;11329 -1;14193 -1;14623 -1;15043 -1;14990 -1;15391 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02997 B07488.61;05770 B07488.78;07972 B07488.79;08020 B07488.63;10855 B07488.65;10108 B07488.106;11329 B07488.120;13264 B07488.67;14193 B07488.119;10154 B07488.107;13311 B07488.83;11419 B07488.71;14239 B07488.73;14623 B07488.124;14990 B07488.85;15043 B07488.75;15391 B07488.77"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02985 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-652971) 33554432, degreeTerms% "02985 1;02992 -1;06533 -1;10268 -1;07972 -1;10855 -1;12635 -1;13793 -1;13311 -1;14239 -1;10589 -1;13745 -1;11329 -1;14193 -1;14754 -1;15229 -1;14990 -1;15391 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02992 B07488.61;06533 B07488.86;07972 B07488.79;10268 B07488.102;10855 B07488.65;10589 B07488.87;11329 B07488.120;13745 B07488.103;14193 B07488.119;12635 B07488.104;13311 B07488.83;13793 B07488.72;14239 B07488.73;14754 B07488.105;14990 B07488.85;15229 B07488.76;15391 B07488.77"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02985 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-318385) 16777216, degreeTerms% "02985 1;02986 -1;08744 -1;10697 -1;10154 -1;11419 -1;12635 -1;13793 -1;13311 -1;14239 -1;13486 -1;14856 -1;14623 -1;15043 -1;14754 -1;15229 -1;14990 -1;15391 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02986 B07488.61;08744 B07488.90;10154 B07488.107;12635 B07488.104;13311 B07488.83;10697 B07488.70;11419 B07488.71;13793 B07488.72;14239 B07488.73;13486 B07488.91;14623 B07488.124;14754 B07488.105;14990 B07488.85;14856 B07488.74;15043 B07488.75;15229 B07488.76;15391 B07488.77"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02985 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (378077) 67108864, degreeTerms% "02985 1;02987 -1;08708 -1;12693 -1;10108 -1;13264 -1;10589 -1;13745 -1;11329 -1;14193 -1;13486 -1;14856 -1;14623 -1;15043 -1;14754 -1;15229 -1;14990 -1;15391 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02987 B07488.61;08708 B07488.92;10108 B07488.106;10589 B07488.87;11329 B07488.120;12693 B07488.66;13264 B07488.67;13745 B07488.103;14193 B07488.119;13486 B07488.91;14623 B07488.124;14754 B07488.105;14990 B07488.85;14856 B07488.74;15043 B07488.75;15229 B07488.76;15391 B07488.77"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06641 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-23459) 1048576, degreeTerms% "06641 1;06647 -1;16614 -1;17389 -1;18706 -1;19722 -1;18786 -1;19799 -1;23067 -1;23416 -1;22315 -1;24404 -1;25952 -1;26971 -1;26370 -1;27189 -1;30629 -1;31148 -1;25234 -1;25424 -1;28426 -1;29076 -1;28647 -1;29340 -1;31514 -1;31896 -1;32329 -1;32850 -1;33303 -1;33930 -1;33516 -1;34024 -1;34193 -1;34389 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06647 B07488.0;16614 B07488.93;17389 B07488.94;18706 B07488.2;19722 B07488.4;18786 B07488.34;19799 B07488.36;23067 B07488.6;23416 B07488.8;22315 B07488.50;24404 B07488.52;25952 B07488.116;26971 B07488.12;26370 B07488.38;27189 B07488.40;30629 B07488.14;31148 B07488.16;25234 B07488.58;25424 B07488.95;28426 B07488.18;29076 B07488.96;28647 B07488.42;29340 B07488.44;31514 B07488.22;31896 B07488.24;32329 B07488.54;32850 B07488.56;33303 B07488.26;33930 B07488.28;33516 B07488.46;34024 B07488.48;34193 B07488.30;34389 B07488.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06641 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1611499) 67108864, degreeTerms% "06641 1;06646 -1;16998 -1;17389 -1;19502 -1;19722 -1;19600 -1;19799 -1;23322 -1;23416 -1;24261 -1;24404 -1;26706 -1;26971 -1;27046 -1;27189 -1;31084 -1;31148 -1;24969 -1;25424 -1;27911 -1;29076 -1;29196 -1;29340 -1;31836 -1;31896 -1;32772 -1;32850 -1;33875 -1;33930 -1;33973 -1;34024 -1;34284 -1;34389 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06646 B07488.0;16998 B07488.99;17389 B07488.94;19502 B07488.3;19722 B07488.4;19600 B07488.35;19799 B07488.36;23322 B07488.7;23416 B07488.8;24261 B07488.51;24404 B07488.52;26706 B07488.11;26971 B07488.12;27046 B07488.39;27189 B07488.40;31084 B07488.15;31148 B07488.16;24969 B07488.59;25424 B07488.95;27911 B07488.19;29076 B07488.96;29196 B07488.43;29340 B07488.44;31836 B07488.23;31896 B07488.24;32772 B07488.55;32850 B07488.56;33875 B07488.27;33930 B07488.28;33973 B07488.47;34024 B07488.48;34284 B07488.31;34389 B07488.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06641 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (367167) 33554432, degreeTerms% "06641 1;06645 -1;18423 -1;18706 -1;19502 -1;19722 -1;22800 -1;23067 -1;23322 -1;23416 -1;25829 -1;25952 -1;26706 -1;26971 -1;30574 -1;30629 -1;31084 -1;31148 -1;27740 -1;28426 -1;27911 -1;29076 -1;31462 -1;31514 -1;31836 -1;31896 -1;33225 -1;33303 -1;33875 -1;33930 -1;34102 -1;34193 -1;34284 -1;34389 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06645 B07488.0;18423 B07488.100;18706 B07488.2;19502 B07488.3;19722 B07488.4;22800 B07488.5;23067 B07488.6;23322 B07488.7;23416 B07488.8;25829 B07488.9;25952 B07488.116;26706 B07488.11;26971 B07488.12;30574 B07488.13;30629 B07488.14;31084 B07488.15;31148 B07488.16;27740 B07488.101;28426 B07488.18;27911 B07488.19;29076 B07488.96;31462 B07488.21;31514 B07488.22;31836 B07488.23;31896 B07488.24;33225 B07488.25;33303 B07488.26;33875 B07488.27;33930 B07488.28;34102 B07488.29;34193 B07488.30;34284 B07488.31;34389 B07488.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06641 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (31343) 16777216, degreeTerms% "06641 1;06644 -1;18550 -1;18786 -1;19600 -1;19799 -1;22800 -1;23067 -1;23322 -1;23416 -1;26207 -1;26370 -1;27046 -1;27189 -1;30574 -1;30629 -1;31084 -1;31148 -1;28526 -1;28647 -1;29196 -1;29340 -1;31462 -1;31514 -1;31836 -1;31896 -1;33438 -1;33516 -1;33973 -1;34024 -1;34102 -1;34193 -1;34284 -1;34389 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06644 B07488.0;18550 B07488.33;18786 B07488.34;19600 B07488.35;19799 B07488.36;22800 B07488.5;23067 B07488.6;23322 B07488.7;23416 B07488.8;26207 B07488.37;26370 B07488.38;27046 B07488.39;27189 B07488.40;30574 B07488.13;30629 B07488.14;31084 B07488.15;31148 B07488.16;28526 B07488.41;28647 B07488.42;29196 B07488.43;29340 B07488.44;31462 B07488.21;31514 B07488.22;31836 B07488.23;31896 B07488.24;33438 B07488.45;33516 B07488.46;33973 B07488.47;34024 B07488.48;34102 B07488.29;34193 B07488.30;34284 B07488.31;34389 B07488.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06641 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1165389) 67108864, degreeTerms% "06641 1;06643 -1;21892 -1;22315 -1;24261 -1;24404 -1;25829 -1;25952 -1;26706 -1;26971 -1;26207 -1;26370 -1;27046 -1;27189 -1;30574 -1;30629 -1;31084 -1;31148 -1;32263 -1;32329 -1;32772 -1;32850 -1;33225 -1;33303 -1;33875 -1;33930 -1;33438 -1;33516 -1;33973 -1;34024 -1;34102 -1;34193 -1;34284 -1;34389 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06643 B07488.0;21892 B07488.49;22315 B07488.50;24261 B07488.51;24404 B07488.52;25829 B07488.9;25952 B07488.116;26706 B07488.11;26971 B07488.12;26207 B07488.37;26370 B07488.38;27046 B07488.39;27189 B07488.40;30574 B07488.13;30629 B07488.14;31084 B07488.15;31148 B07488.16;32263 B07488.53;32329 B07488.54;32772 B07488.55;32850 B07488.56;33225 B07488.25;33303 B07488.26;33875 B07488.27;33930 B07488.28;33438 B07488.45;33516 B07488.46;33973 B07488.47;34024 B07488.48;34102 B07488.29;34193 B07488.30;34284 B07488.31;34389 B07488.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07648
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07664

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06641 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2167179) 67108864, degreeTerms% "06641 1;06642 -1;24740 -1;25234 -1;24969 -1;25424 -1;27740 -1;28426 -1;27911 -1;29076 -1;28526 -1;28647 -1;29196 -1;29340 -1;31462 -1;31514 -1;31836 -1;31896 -1;32263 -1;32329 -1;32772 -1;32850 -1;33225 -1;33303 -1;33875 -1;33930 -1;33438 -1;33516 -1;33973 -1;34024 -1;34102 -1;34193 -1;34284 -1;34389 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06642 B07488.0;24740 B07488.57;25234 B07488.58;24969 B07488.59;25424 B07488.95;27740 B07488.101;28426 B07488.18;27911 B07488.19;29076 B07488.96;28526 B07488.41;28647 B07488.42;29196 B07488.43;29340 B07488.44;31462 B07488.21;31514 B07488.22;31836 B07488.23;31896 B07488.24;32263 B07488.53;32329 B07488.54;32772 B07488.55;32850 B07488.56;33225 B07488.25;33303 B07488.26;33875 B07488.27;33930 B07488.28;33438 B07488.45;33516 B07488.46;33973 B07488.47;34024 B07488.48;34102 B07488.29;34193 B07488.30;34284 B07488.31;34389 B07488.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03061 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-32453) 4194304, degreeTerms% "03061 1;03064 -1;06654 -1;08065 -1;10252 -1;10921 -1;10711 -1;11473 -1;13808 -1;14319 -1;12739 -1;13347 -1;13773 -1;14285 -1;14875 -1;15124 -1;15253 -1;15415 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03064 B07488.61;06654 B07488.62;08065 B07488.63;10252 B07488.112;10921 B07488.65;12739 B07488.66;13347 B07488.67;13773 B07488.68;14285 B07488.119;10711 B07488.70;11473 B07488.71;13808 B07488.113;14319 B07488.73;14875 B07488.111;15124 B07488.75;15253 B07488.76;15415 B07488.77"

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
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03061 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-243863) 16777216, degreeTerms% "03061 1;03073 -1;05813 -1;08065 -1;08045 -1;10921 -1;10182 -1;11473 -1;13368 -1;14319 -1;10207 -1;13347 -1;11457 -1;14285 -1;14635 -1;15124 -1;15104 -1;15415 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03073 B07488.61;05813 B07488.78;08045 B07488.79;08065 B07488.63;10921 B07488.65;10207 B07488.80;11457 B07488.120;13347 B07488.67;14285 B07488.119;10182 B07488.107;13368 B07488.83;11473 B07488.71;14319 B07488.73;14635 B07488.84;15104 B07488.85;15124 B07488.75;15415 B07488.77"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03061 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-567867) 33554432, degreeTerms% "03061 1;03068 -1;06512 -1;10252 -1;08045 -1;10921 -1;12589 -1;13808 -1;13368 -1;14319 -1;10582 -1;13773 -1;11457 -1;14285 -1;14781 -1;15253 -1;15104 -1;15415 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03068 B07488.61;06512 B07488.86;08045 B07488.79;10252 B07488.112;10921 B07488.65;10582 B07488.87;11457 B07488.120;13773 B07488.68;14285 B07488.119;12589 B07488.104;13368 B07488.83;13808 B07488.113;14319 B07488.73;14781 B07488.89;15104 B07488.85;15253 B07488.76;15415 B07488.77"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03061 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-735027) 67108864, degreeTerms% "03061 1;03062 -1;08716 -1;10711 -1;10182 -1;11473 -1;12589 -1;13808 -1;13368 -1;14319 -1;13522 -1;14875 -1;14635 -1;15124 -1;14781 -1;15253 -1;15104 -1;15415 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03062 B07488.61;08716 B07488.90;10182 B07488.107;12589 B07488.104;13368 B07488.83;10711 B07488.70;11473 B07488.71;13808 B07488.113;14319 B07488.73;13522 B07488.123;14635 B07488.84;14781 B07488.89;15104 B07488.85;14875 B07488.111;15124 B07488.75;15253 B07488.76;15415 B07488.77"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (1, 4), (1, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03061 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1519133) 67108864, degreeTerms% "03061 1;03063 -1;08904 -1;12739 -1;10207 -1;13347 -1;10582 -1;13773 -1;11457 -1;14285 -1;13522 -1;14875 -1;14635 -1;15124 -1;14781 -1;15253 -1;15104 -1;15415 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03063 B07488.61;08904 B07488.92;10207 B07488.80;10582 B07488.87;11457 B07488.120;12739 B07488.66;13347 B07488.67;13773 B07488.68;14285 B07488.119;13522 B07488.123;14635 B07488.84;14781 B07488.89;15104 B07488.85;14875 B07488.111;15124 B07488.75;15253 B07488.76;15415 B07488.77"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨763, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06648 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-436529) 67108864, degreeTerms% "06648 1;06654 -1;16615 -1;17390 -1;18703 -1;19725 -1;18788 -1;19800 -1;23070 -1;23419 -1;22325 -1;24409 -1;25954 -1;26980 -1;26379 -1;27195 -1;30630 -1;31149 -1;25237 -1;25426 -1;28432 -1;29080 -1;28653 -1;29346 -1;31515 -1;31897 -1;32330 -1;32851 -1;33304 -1;33931 -1;33517 -1;34025 -1;34194 -1;34390 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06654 B07488.0;16615 B07488.93;17390 B07488.94;18703 B07488.2;19725 B07488.4;18788 B07488.34;19800 B07488.36;23070 B07488.6;23419 B07488.8;22325 B07488.50;24409 B07488.52;25954 B07488.10;26980 B07488.12;26379 B07488.38;27195 B07488.40;30630 B07488.14;31149 B07488.16;25237 B07488.58;25426 B07488.95;28432 B07488.18;29080 B07488.96;28653 B07488.42;29346 B07488.44;31515 B07488.22;31897 B07488.24;32330 B07488.54;32851 B07488.56;33304 B07488.26;33931 B07488.28;33517 B07488.46;34025 B07488.48;34194 B07488.30;34390 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06648 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-305303) 16777216, degreeTerms% "06648 1;06653 -1;17013 -1;17390 -1;19503 -1;19725 -1;19602 -1;19800 -1;23324 -1;23419 -1;24266 -1;24409 -1;26715 -1;26980 -1;27050 -1;27195 -1;31094 -1;31149 -1;24983 -1;25426 -1;27931 -1;29080 -1;29202 -1;29346 -1;31846 -1;31897 -1;32773 -1;32851 -1;33876 -1;33931 -1;33974 -1;34025 -1;34285 -1;34390 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06653 B07488.0;17013 B07488.99;17390 B07488.94;19503 B07488.3;19725 B07488.4;19602 B07488.35;19800 B07488.36;23324 B07488.7;23419 B07488.8;24266 B07488.117;24409 B07488.52;26715 B07488.11;26980 B07488.12;27050 B07488.39;27195 B07488.40;31094 B07488.15;31149 B07488.16;24983 B07488.59;25426 B07488.95;27931 B07488.19;29080 B07488.96;29202 B07488.43;29346 B07488.44;31846 B07488.23;31897 B07488.24;32773 B07488.55;32851 B07488.56;33876 B07488.27;33931 B07488.28;33974 B07488.47;34025 B07488.48;34285 B07488.31;34390 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06648 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-16047) 2097152, degreeTerms% "06648 1;06652 -1;18419 -1;18703 -1;19503 -1;19725 -1;22803 -1;23070 -1;23324 -1;23419 -1;25828 -1;25954 -1;26715 -1;26980 -1;30584 -1;30630 -1;31094 -1;31149 -1;27753 -1;28432 -1;27931 -1;29080 -1;31472 -1;31515 -1;31846 -1;31897 -1;33226 -1;33304 -1;33876 -1;33931 -1;34103 -1;34194 -1;34285 -1;34390 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06652 B07488.0;18419 B07488.100;18703 B07488.2;19503 B07488.3;19725 B07488.4;22803 B07488.5;23070 B07488.6;23324 B07488.7;23419 B07488.8;25828 B07488.9;25954 B07488.10;26715 B07488.11;26980 B07488.12;30584 B07488.13;30630 B07488.14;31094 B07488.15;31149 B07488.16;27753 B07488.101;28432 B07488.18;27931 B07488.19;29080 B07488.96;31472 B07488.21;31515 B07488.22;31846 B07488.23;31897 B07488.24;33226 B07488.25;33304 B07488.26;33876 B07488.27;33931 B07488.28;34103 B07488.29;34194 B07488.30;34285 B07488.31;34390 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06648 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-996645) 67108864, degreeTerms% "06648 1;06651 -1;18547 -1;18788 -1;19602 -1;19800 -1;22803 -1;23070 -1;23324 -1;23419 -1;26206 -1;26379 -1;27050 -1;27195 -1;30584 -1;30630 -1;31094 -1;31149 -1;28532 -1;28653 -1;29202 -1;29346 -1;31472 -1;31515 -1;31846 -1;31897 -1;33439 -1;33517 -1;33974 -1;34025 -1;34103 -1;34194 -1;34285 -1;34390 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06651 B07488.0;18547 B07488.33;18788 B07488.34;19602 B07488.35;19800 B07488.36;22803 B07488.5;23070 B07488.6;23324 B07488.7;23419 B07488.8;26206 B07488.37;26379 B07488.38;27050 B07488.39;27195 B07488.40;30584 B07488.13;30630 B07488.14;31094 B07488.15;31149 B07488.16;28532 B07488.41;28653 B07488.42;29202 B07488.43;29346 B07488.44;31472 B07488.21;31515 B07488.22;31846 B07488.23;31897 B07488.24;33439 B07488.45;33517 B07488.46;33974 B07488.47;34025 B07488.48;34103 B07488.29;34194 B07488.30;34285 B07488.31;34390 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06648 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2029779) 33554432, degreeTerms% "06648 1;06650 -1;21902 -1;22325 -1;24266 -1;24409 -1;25828 -1;25954 -1;26715 -1;26980 -1;26206 -1;26379 -1;27050 -1;27195 -1;30584 -1;30630 -1;31094 -1;31149 -1;32264 -1;32330 -1;32773 -1;32851 -1;33226 -1;33304 -1;33876 -1;33931 -1;33439 -1;33517 -1;33974 -1;34025 -1;34103 -1;34194 -1;34285 -1;34390 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06650 B07488.0;21902 B07488.49;22325 B07488.50;24266 B07488.117;24409 B07488.52;25828 B07488.9;25954 B07488.10;26715 B07488.11;26980 B07488.12;26206 B07488.37;26379 B07488.38;27050 B07488.39;27195 B07488.40;30584 B07488.13;30630 B07488.14;31094 B07488.15;31149 B07488.16;32264 B07488.53;32330 B07488.54;32773 B07488.55;32851 B07488.56;33226 B07488.25;33304 B07488.26;33876 B07488.27;33931 B07488.28;33439 B07488.45;33517 B07488.46;33974 B07488.47;34025 B07488.48;34103 B07488.29;34194 B07488.30;34285 B07488.31;34390 B07488.32"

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
  DegreeReuse.fromVerified 4 ⟨763, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v06648 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-298461) 16777216, degreeTerms% "06648 1;06649 -1;24755 -1;25237 -1;24983 -1;25426 -1;27753 -1;28432 -1;27931 -1;29080 -1;28532 -1;28653 -1;29202 -1;29346 -1;31472 -1;31515 -1;31846 -1;31897 -1;32264 -1;32330 -1;32773 -1;32851 -1;33226 -1;33304 -1;33876 -1;33931 -1;33439 -1;33517 -1;33974 -1;34025 -1;34103 -1;34194 -1;34285 -1;34390 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "06649 B07488.0;24755 B07488.57;25237 B07488.58;24983 B07488.59;25426 B07488.95;27753 B07488.101;28432 B07488.18;27931 B07488.19;29080 B07488.96;28532 B07488.41;28653 B07488.42;29202 B07488.43;29346 B07488.44;31472 B07488.21;31515 B07488.22;31846 B07488.23;31897 B07488.24;32264 B07488.53;32330 B07488.54;32773 B07488.55;32851 B07488.56;33226 B07488.25;33304 B07488.26;33876 B07488.27;33931 B07488.28;33439 B07488.45;33517 B07488.46;33974 B07488.47;34025 B07488.48;34103 B07488.29;34194 B07488.30;34285 B07488.31;34390 B07488.32"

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
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03104 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-606389) 33554432, degreeTerms% "03104 1;03109 -1;06661 -1;08072 -1;10417 -1;11486 -1;10480 -1;11531 -1;13832 -1;14332 -1;12880 -1;14496 -1;14687 -1;15132 -1;14832 -1;15203 -1;15457 -1;15637 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03109 B07488.127;06661 B07488.128;08072 B07488.129;10417 B07488.130;11486 B07488.131;10480 B07488.132;11531 B07488.133;13832 B07488.134;14332 B07488.135;12880 B07488.136;14496 B07488.137;14687 B07488.138;15132 B07488.139;14832 B07488.140;15203 B07488.141;15457 B07488.142;15637 B07488.143"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03104 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-252259) 33554432, degreeTerms% "03104 1;03108 -1;06771 -1;08072 -1;10625 -1;11486 -1;10709 -1;11531 -1;13970 -1;14332 -1;13008 -1;14496 -1;14723 -1;15132 -1;14873 -1;15203 -1;15486 -1;15637 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03108 B07488.127;06771 B07488.144;08072 B07488.129;10625 B07488.145;11486 B07488.131;10709 B07488.146;11531 B07488.133;13970 B07488.147;14332 B07488.135;13008 B07488.148;14496 B07488.137;14723 B07488.149;15132 B07488.139;14873 B07488.150;15203 B07488.141;15486 B07488.151;15637 B07488.143"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03104 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1135965) 33554432, degreeTerms% "03104 1;03107 -1;08342 -1;10417 -1;10625 -1;11486 -1;10998 -1;13832 -1;13970 -1;14332 -1;11118 -1;14687 -1;14723 -1;15132 -1;11789 -1;15457 -1;15486 -1;15637 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03107 B07488.127;08342 B07488.152;10417 B07488.130;10625 B07488.145;11486 B07488.131;10998 B07488.153;13832 B07488.134;13970 B07488.147;14332 B07488.135;11118 B07488.154;14687 B07488.138;14723 B07488.149;15132 B07488.139;11789 B07488.155;15457 B07488.142;15486 B07488.151;15637 B07488.143"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03104 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-190639) 16777216, degreeTerms% "03104 1;03106 -1;08443 -1;10480 -1;10709 -1;11531 -1;10998 -1;13832 -1;13970 -1;14332 -1;11246 -1;14832 -1;14873 -1;15203 -1;11789 -1;15457 -1;15486 -1;15637 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03106 B07488.127;08443 B07488.156;10480 B07488.132;10709 B07488.146;11531 B07488.133;10998 B07488.153;13832 B07488.134;13970 B07488.147;14332 B07488.135;11246 B07488.157;14832 B07488.140;14873 B07488.150;15203 B07488.141;11789 B07488.155;15457 B07488.142;15486 B07488.151;15637 B07488.143"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07664
end
