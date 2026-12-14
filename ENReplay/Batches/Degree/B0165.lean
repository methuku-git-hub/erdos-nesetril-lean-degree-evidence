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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows10560
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781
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
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P042
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P049
public import ENReplay.Keys.P051
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P057
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows10560

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08789 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-4305575) 67108864, degreeTerms% "08789 1;08795 -1;17806 -1;19582 -1;19634 -1;20975 -1;22783 -1;26808 -1;26871 -1;30800 -1;22988 -1;27035 -1;27086 -1;31057 -1;30551 -1;36840 -1;36884 -1;37950 -1;32114 -1;32313 -1;32669 -1;33287 -1;38174 -1;38219 -1;38740 -1;38793 -1;38324 -1;38865 -1;38942 -1;39106 -1;39250 -1;39419 -1;39588 -1;39784 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08795 B10560.0;17806 B10560.1;19582 B10560.2;19634 B10560.3;20975 B10560.4;22783 B10560.5;26808 B10560.6;26871 B10560.7;30800 B10560.8;22988 B10560.9;27035 B10560.10;27086 B10560.11;31057 B10560.12;30551 B10560.13;36840 B10560.14;36884 B10560.15;37950 B10560.16;32114 B10560.17;32313 B10560.18;32669 B10560.19;33287 B10560.20;38174 B10560.21;38219 B10560.22;38740 B10560.23;38793 B10560.24;38324 B10560.25;38865 B10560.26;38942 B10560.27;39106 B10560.28;39250 B10560.29;39419 B10560.30;39588 B10560.31;39784 B10560.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08789 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-6665113) 67108864, degreeTerms% "08789 1;08794 -1;18195 -1;19582 -1;20095 -1;20975 -1;24848 -1;26808 -1;28239 -1;30800 -1;26568 -1;27035 -1;30913 -1;31057 -1;34900 -1;36840 -1;37895 -1;37950 -1;27677 -1;32313 -1;29807 -1;33287 -1;35034 -1;38219 -1;37189 -1;38793 -1;38822 -1;38865 -1;39015 -1;39106 -1;39328 -1;39419 -1;39679 -1;39784 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08794 B10560.0;18195 B10560.33;19582 B10560.2;20095 B10560.34;20975 B10560.4;24848 B10560.35;26808 B10560.6;28239 B10560.36;30800 B10560.8;26568 B10560.37;27035 B10560.10;30913 B10560.38;31057 B10560.12;34900 B10560.39;36840 B10560.14;37895 B10560.40;37950 B10560.16;27677 B10560.41;32313 B10560.18;29807 B10560.42;33287 B10560.20;35034 B10560.43;38219 B10560.22;37189 B10560.44;38793 B10560.24;38822 B10560.45;38865 B10560.26;39015 B10560.46;39106 B10560.28;39328 B10560.47;39419 B10560.30;39679 B10560.48;39784 B10560.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08789 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1890981) 33554432, degreeTerms% "08789 1;08793 -1;18526 -1;19634 -1;20095 -1;20975 -1;26439 -1;26871 -1;28239 -1;30800 -1;26740 -1;27086 -1;30913 -1;31057 -1;36791 -1;36884 -1;37895 -1;37950 -1;28494 -1;32669 -1;29807 -1;33287 -1;37076 -1;38740 -1;37189 -1;38793 -1;38899 -1;38942 -1;39015 -1;39106 -1;39497 -1;39588 -1;39679 -1;39784 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08793 B10560.0;18526 B10560.49;19634 B10560.3;20095 B10560.34;20975 B10560.4;26439 B10560.50;26871 B10560.7;28239 B10560.36;30800 B10560.8;26740 B10560.51;27086 B10560.11;30913 B10560.38;31057 B10560.12;36791 B10560.52;36884 B10560.15;37895 B10560.40;37950 B10560.16;28494 B10560.53;32669 B10560.19;29807 B10560.42;33287 B10560.20;37076 B10560.54;38740 B10560.23;37189 B10560.44;38793 B10560.24;38899 B10560.55;38942 B10560.27;39015 B10560.46;39106 B10560.28;39497 B10560.56;39588 B10560.31;39679 B10560.48;39784 B10560.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08789 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3498649) 33554432, degreeTerms% "08789 1;08792 -1;21878 -1;22783 -1;24848 -1;26808 -1;26439 -1;26871 -1;28239 -1;30800 -1;28160 -1;30551 -1;34900 -1;36840 -1;36791 -1;36884 -1;37895 -1;37950 -1;32223 -1;38174 -1;35034 -1;38219 -1;37076 -1;38740 -1;37189 -1;38793 -1;39172 -1;39250 -1;39328 -1;39419 -1;39497 -1;39588 -1;39679 -1;39784 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08792 B10560.0;21878 B10560.57;22783 B10560.5;24848 B10560.35;26808 B10560.6;26439 B10560.50;26871 B10560.7;28239 B10560.36;30800 B10560.8;28160 B10560.58;30551 B10560.13;34900 B10560.39;36840 B10560.14;36791 B10560.52;36884 B10560.15;37895 B10560.40;37950 B10560.16;32223 B10560.59;38174 B10560.21;35034 B10560.43;38219 B10560.22;37076 B10560.54;38740 B10560.23;37189 B10560.44;38793 B10560.24;39172 B10560.60;39250 B10560.29;39328 B10560.47;39419 B10560.30;39497 B10560.56;39588 B10560.31;39679 B10560.48;39784 B10560.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08789 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3425867) 67108864, degreeTerms% "08789 1;08791 -1;22542 -1;22988 -1;26568 -1;27035 -1;26740 -1;27086 -1;30913 -1;31057 -1;28160 -1;30551 -1;34900 -1;36840 -1;36791 -1;36884 -1;37895 -1;37950 -1;38279 -1;38324 -1;38822 -1;38865 -1;38899 -1;38942 -1;39015 -1;39106 -1;39172 -1;39250 -1;39328 -1;39419 -1;39497 -1;39588 -1;39679 -1;39784 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08791 B10560.0;22542 B10560.61;22988 B10560.9;26568 B10560.37;27035 B10560.10;26740 B10560.51;27086 B10560.11;30913 B10560.38;31057 B10560.12;28160 B10560.58;30551 B10560.13;34900 B10560.39;36840 B10560.14;36791 B10560.52;36884 B10560.15;37895 B10560.40;37950 B10560.16;38279 B10560.62;38324 B10560.25;38822 B10560.45;38865 B10560.26;38899 B10560.55;38942 B10560.27;39015 B10560.46;39106 B10560.28;39172 B10560.60;39250 B10560.29;39328 B10560.47;39419 B10560.30;39497 B10560.56;39588 B10560.31;39679 B10560.48;39784 B10560.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08789 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1536977) 8388608, degreeTerms% "08789 1;08790 -1;26503 -1;32114 -1;27677 -1;32313 -1;28494 -1;32669 -1;29807 -1;33287 -1;32223 -1;38174 -1;35034 -1;38219 -1;37076 -1;38740 -1;37189 -1;38793 -1;38279 -1;38324 -1;38822 -1;38865 -1;38899 -1;38942 -1;39015 -1;39106 -1;39172 -1;39250 -1;39328 -1;39419 -1;39497 -1;39588 -1;39679 -1;39784 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08790 B10560.0;26503 B10560.63;32114 B10560.17;27677 B10560.41;32313 B10560.18;28494 B10560.53;32669 B10560.19;29807 B10560.42;33287 B10560.20;32223 B10560.59;38174 B10560.21;35034 B10560.43;38219 B10560.22;37076 B10560.54;38740 B10560.23;37189 B10560.44;38793 B10560.24;38279 B10560.62;38324 B10560.25;38822 B10560.45;38865 B10560.26;38899 B10560.55;38942 B10560.27;39015 B10560.46;39106 B10560.28;39172 B10560.60;39250 B10560.29;39328 B10560.47;39419 B10560.30;39497 B10560.56;39588 B10560.31;39679 B10560.48;39784 B10560.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08796 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-4868625) 67108864, degreeTerms% "08796 1;08802 -1;17807 -1;19583 -1;19635 -1;20976 -1;22787 -1;26809 -1;26873 -1;30801 -1;22984 -1;27034 -1;27084 -1;31056 -1;30554 -1;36841 -1;36885 -1;37951 -1;32118 -1;32318 -1;32677 -1;33292 -1;38175 -1;38223 -1;38745 -1;38795 -1;38323 -1;38864 -1;38941 -1;39107 -1;39251 -1;39420 -1;39589 -1;39785 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08802 B10560.0;17807 B10560.1;19583 B10560.2;19635 B10560.3;20976 B10560.4;22787 B10560.5;26809 B10560.6;26873 B10560.7;30801 B10560.8;22984 B10560.9;27034 B10560.10;27084 B10560.11;31056 B10560.12;30554 B10560.13;36841 B10560.14;36885 B10560.15;37951 B10560.16;32118 B10560.17;32318 B10560.18;32677 B10560.19;33292 B10560.20;38175 B10560.21;38223 B10560.22;38745 B10560.23;38795 B10560.64;38323 B10560.25;38864 B10560.26;38941 B10560.27;39107 B10560.28;39251 B10560.29;39420 B10560.30;39589 B10560.31;39785 B10560.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08796 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-120039) 1048576, degreeTerms% "08796 1;08801 -1;18196 -1;19583 -1;20099 -1;20976 -1;24854 -1;26809 -1;28248 -1;30801 -1;26566 -1;27034 -1;30912 -1;31056 -1;34903 -1;36841 -1;37896 -1;37951 -1;27681 -1;32318 -1;29811 -1;33292 -1;35043 -1;38223 -1;37194 -1;38795 -1;38821 -1;38864 -1;39016 -1;39107 -1;39329 -1;39420 -1;39680 -1;39785 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08801 B10560.0;18196 B10560.33;19583 B10560.2;20099 B10560.34;20976 B10560.4;24854 B10560.35;26809 B10560.6;28248 B10560.36;30801 B10560.8;26566 B10560.37;27034 B10560.10;30912 B10560.38;31056 B10560.12;34903 B10560.39;36841 B10560.14;37896 B10560.40;37951 B10560.16;27681 B10560.41;32318 B10560.18;29811 B10560.42;33292 B10560.20;35043 B10560.43;38223 B10560.22;37194 B10560.44;38795 B10560.64;38821 B10560.45;38864 B10560.26;39016 B10560.46;39107 B10560.28;39329 B10560.47;39420 B10560.30;39680 B10560.48;39785 B10560.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08796 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3523111) 67108864, degreeTerms% "08796 1;08800 -1;18533 -1;19635 -1;20099 -1;20976 -1;26440 -1;26873 -1;28248 -1;30801 -1;26738 -1;27084 -1;30912 -1;31056 -1;36792 -1;36885 -1;37896 -1;37951 -1;28509 -1;32677 -1;29811 -1;33292 -1;37082 -1;38745 -1;37194 -1;38795 -1;38898 -1;38941 -1;39016 -1;39107 -1;39498 -1;39589 -1;39680 -1;39785 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08800 B10560.0;18533 B10560.49;19635 B10560.3;20099 B10560.34;20976 B10560.4;26440 B10560.50;26873 B10560.7;28248 B10560.36;30801 B10560.8;26738 B10560.51;27084 B10560.11;30912 B10560.38;31056 B10560.12;36792 B10560.52;36885 B10560.15;37896 B10560.40;37951 B10560.16;28509 B10560.53;32677 B10560.19;29811 B10560.42;33292 B10560.20;37082 B10560.54;38745 B10560.23;37194 B10560.44;38795 B10560.64;38898 B10560.55;38941 B10560.27;39016 B10560.46;39107 B10560.28;39498 B10560.56;39589 B10560.31;39680 B10560.48;39785 B10560.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08796 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2355467) 33554432, degreeTerms% "08796 1;08799 -1;21896 -1;22787 -1;24854 -1;26809 -1;26440 -1;26873 -1;28248 -1;30801 -1;28178 -1;30554 -1;34903 -1;36841 -1;36792 -1;36885 -1;37896 -1;37951 -1;32249 -1;38175 -1;35043 -1;38223 -1;37082 -1;38745 -1;37194 -1;38795 -1;39173 -1;39251 -1;39329 -1;39420 -1;39498 -1;39589 -1;39680 -1;39785 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08799 B10560.0;21896 B10560.57;22787 B10560.5;24854 B10560.35;26809 B10560.6;26440 B10560.50;26873 B10560.7;28248 B10560.36;30801 B10560.8;28178 B10560.58;30554 B10560.13;34903 B10560.39;36841 B10560.14;36792 B10560.52;36885 B10560.15;37896 B10560.40;37951 B10560.16;32249 B10560.59;38175 B10560.21;35043 B10560.43;38223 B10560.22;37082 B10560.54;38745 B10560.23;37194 B10560.44;38795 B10560.64;39173 B10560.60;39251 B10560.29;39329 B10560.47;39420 B10560.30;39498 B10560.56;39589 B10560.31;39680 B10560.48;39785 B10560.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08796 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-411501) 8388608, degreeTerms% "08796 1;08798 -1;22534 -1;22984 -1;26566 -1;27034 -1;26738 -1;27084 -1;30912 -1;31056 -1;28178 -1;30554 -1;34903 -1;36841 -1;36792 -1;36885 -1;37896 -1;37951 -1;38268 -1;38323 -1;38821 -1;38864 -1;38898 -1;38941 -1;39016 -1;39107 -1;39173 -1;39251 -1;39329 -1;39420 -1;39498 -1;39589 -1;39680 -1;39785 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08798 B10560.0;22534 B10560.65;22984 B10560.9;26566 B10560.37;27034 B10560.10;26738 B10560.51;27084 B10560.11;30912 B10560.38;31056 B10560.12;28178 B10560.58;30554 B10560.13;34903 B10560.39;36841 B10560.14;36792 B10560.52;36885 B10560.15;37896 B10560.40;37951 B10560.16;38268 B10560.66;38323 B10560.25;38821 B10560.45;38864 B10560.26;38898 B10560.55;38941 B10560.27;39016 B10560.46;39107 B10560.28;39173 B10560.60;39251 B10560.29;39329 B10560.47;39420 B10560.30;39498 B10560.56;39589 B10560.31;39680 B10560.48;39785 B10560.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08796 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-396519) 8388608, degreeTerms% "08796 1;08797 -1;26504 -1;32118 -1;27681 -1;32318 -1;28509 -1;32677 -1;29811 -1;33292 -1;32249 -1;38175 -1;35043 -1;38223 -1;37082 -1;38745 -1;37194 -1;38795 -1;38268 -1;38323 -1;38821 -1;38864 -1;38898 -1;38941 -1;39016 -1;39107 -1;39173 -1;39251 -1;39329 -1;39420 -1;39498 -1;39589 -1;39680 -1;39785 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08797 B10560.0;26504 B10560.63;32118 B10560.17;27681 B10560.41;32318 B10560.18;28509 B10560.53;32677 B10560.19;29811 B10560.42;33292 B10560.20;32249 B10560.59;38175 B10560.21;35043 B10560.43;38223 B10560.22;37082 B10560.54;38745 B10560.23;37194 B10560.44;38795 B10560.64;38268 B10560.66;38323 B10560.25;38821 B10560.45;38864 B10560.26;38898 B10560.55;38941 B10560.27;39016 B10560.46;39107 B10560.28;39173 B10560.60;39251 B10560.29;39329 B10560.47;39420 B10560.30;39498 B10560.56;39589 B10560.31;39680 B10560.48;39785 B10560.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02788 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-18121) 2097152, degreeTerms% "02788 1;02790 -1;08809 -1;10055 -1;10415 -1;11259 -1;12589 -1;13141 -1;13625 -1;14053 -1;13605 -1;14602 -1;14686 -1;14883 -1;14781 -1;14956 -1;15128 -1;15290 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02790 B10560.67;08809 B10560.68;10055 B10560.69;10415 B10560.70;11259 B10560.71;12589 B10560.72;13141 B10560.73;13625 B10560.74;14053 B10560.75;13605 B10560.76;14602 B10560.77;14686 B10560.78;14883 B10560.79;14781 B10560.80;14956 B10560.81;15128 B10560.82;15290 B10560.83"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02788 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (215193) 67108864, degreeTerms% "02788 1;02802 -1;05689 -1;10055 -1;07869 -1;11259 -1;07912 -1;13141 -1;10728 -1;14053 -1;10113 -1;14602 -1;13190 -1;14883 -1;11341 -1;14956 -1;14103 -1;15290 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02802 B10560.67;05689 B10560.84;07869 B10560.85;07912 B10560.86;10728 B10560.87;10055 B10560.69;11259 B10560.71;13141 B10560.73;14053 B10560.75;10113 B10560.88;13190 B10560.89;11341 B10560.90;14103 B10560.91;14602 B10560.77;14883 B10560.79;14956 B10560.81;15290 B10560.83"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02788 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1116939) 67108864, degreeTerms% "02788 1;02797 -1;06406 -1;10415 -1;07869 -1;11259 -1;10218 -1;13625 -1;10728 -1;14053 -1;12647 -1;14686 -1;13190 -1;14883 -1;13662 -1;15128 -1;14103 -1;15290 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02797 B10560.67;06406 B10560.92;07869 B10560.85;10218 B10560.93;10728 B10560.87;10415 B10560.70;11259 B10560.71;13625 B10560.74;14053 B10560.75;12647 B10560.94;13190 B10560.89;13662 B10560.95;14103 B10560.91;14686 B10560.78;14883 B10560.79;15128 B10560.82;15290 B10560.83"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02788 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-450883) 67108864, degreeTerms% "02788 1;02793 -1;06587 -1;12589 -1;07912 -1;13141 -1;10218 -1;13625 -1;10728 -1;14053 -1;10657 -1;14781 -1;11341 -1;14956 -1;13662 -1;15128 -1;14103 -1;15290 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02793 B10560.67;06587 B10560.96;07912 B10560.86;10218 B10560.93;10728 B10560.87;12589 B10560.72;13141 B10560.73;13625 B10560.74;14053 B10560.75;10657 B10560.97;11341 B10560.90;13662 B10560.95;14103 B10560.91;14781 B10560.80;14956 B10560.81;15128 B10560.82;15290 B10560.83"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10560
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10576

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02788 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-384209) 67108864, degreeTerms% "02788 1;02789 -1;08840 -1;13605 -1;10113 -1;14602 -1;12647 -1;14686 -1;13190 -1;14883 -1;10657 -1;14781 -1;11341 -1;14956 -1;13662 -1;15128 -1;14103 -1;15290 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02789 B10560.67;08840 B10560.98;10113 B10560.88;12647 B10560.94;13190 B10560.89;10657 B10560.97;11341 B10560.90;13662 B10560.95;14103 B10560.91;13605 B10560.76;14602 B10560.77;14686 B10560.78;14883 B10560.79;14781 B10560.80;14956 B10560.81;15128 B10560.82;15290 B10560.83"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08803 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-246905) 8388608, degreeTerms% "08803 1;08809 -1;17808 -1;19584 -1;19639 -1;20977 -1;22803 -1;26811 -1;26877 -1;30803 -1;23004 -1;27036 -1;27090 -1;31059 -1;30584 -1;36850 -1;36888 -1;37958 -1;32082 -1;32265 -1;32642 -1;33227 -1;38146 -1;38182 -1;38722 -1;38747 -1;38338 -1;38866 -1;38945 -1;39108 -1;39252 -1;39421 -1;39590 -1;39786 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08809 B10560.0;17808 B10560.1;19584 B10560.2;19639 B10560.3;20977 B10560.4;22803 B10560.5;26811 B10560.6;26877 B10560.7;30803 B10560.8;23004 B10560.9;27036 B10560.10;27090 B10560.11;31059 B10560.12;30584 B10560.13;36850 B10560.99;36888 B10560.15;37958 B10560.16;32082 B10560.17;32265 B10560.18;32642 B10560.19;33227 B10560.20;38146 B10560.100;38182 B10560.22;38722 B10560.23;38747 B10560.24;38338 B10560.25;38866 B10560.26;38945 B10560.27;39108 B10560.28;39252 B10560.29;39421 B10560.30;39590 B10560.31;39786 B10560.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08803 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1070685) 67108864, degreeTerms% "08803 1;08808 -1;18164 -1;19584 -1;20064 -1;20977 -1;24820 -1;26811 -1;28190 -1;30803 -1;26576 -1;27036 -1;30915 -1;31059 -1;34884 -1;36850 -1;37897 -1;37958 -1;27635 -1;32265 -1;29754 -1;33227 -1;35011 -1;38182 -1;37127 -1;38747 -1;38823 -1;38866 -1;39017 -1;39108 -1;39330 -1;39421 -1;39681 -1;39786 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08808 B10560.0;18164 B10560.33;19584 B10560.2;20064 B10560.34;20977 B10560.4;24820 B10560.35;26811 B10560.6;28190 B10560.36;30803 B10560.8;26576 B10560.37;27036 B10560.10;30915 B10560.38;31059 B10560.12;34884 B10560.39;36850 B10560.99;37897 B10560.40;37958 B10560.16;27635 B10560.41;32265 B10560.18;29754 B10560.42;33227 B10560.20;35011 B10560.43;38182 B10560.22;37127 B10560.44;38747 B10560.24;38823 B10560.45;38866 B10560.26;39017 B10560.46;39108 B10560.28;39330 B10560.47;39421 B10560.30;39681 B10560.48;39786 B10560.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08803 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1451549) 67108864, degreeTerms% "08803 1;08807 -1;18512 -1;19639 -1;20064 -1;20977 -1;26443 -1;26877 -1;28190 -1;30803 -1;26752 -1;27090 -1;30915 -1;31059 -1;36796 -1;36888 -1;37897 -1;37958 -1;28478 -1;32642 -1;29754 -1;33227 -1;37055 -1;38722 -1;37127 -1;38747 -1;38902 -1;38945 -1;39017 -1;39108 -1;39499 -1;39590 -1;39681 -1;39786 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08807 B10560.0;18512 B10560.49;19639 B10560.3;20064 B10560.34;20977 B10560.4;26443 B10560.101;26877 B10560.7;28190 B10560.36;30803 B10560.8;26752 B10560.51;27090 B10560.11;30915 B10560.38;31059 B10560.12;36796 B10560.102;36888 B10560.15;37897 B10560.40;37958 B10560.16;28478 B10560.53;32642 B10560.19;29754 B10560.42;33227 B10560.20;37055 B10560.103;38722 B10560.23;37127 B10560.44;38747 B10560.24;38902 B10560.55;38945 B10560.27;39017 B10560.46;39108 B10560.28;39499 B10560.56;39590 B10560.31;39681 B10560.48;39786 B10560.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08803 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-389835) 67108864, degreeTerms% "08803 1;08806 -1;21897 -1;22803 -1;24820 -1;26811 -1;26443 -1;26877 -1;28190 -1;30803 -1;28189 -1;30584 -1;34884 -1;36850 -1;36796 -1;36888 -1;37897 -1;37958 -1;32255 -1;38146 -1;35011 -1;38182 -1;37055 -1;38722 -1;37127 -1;38747 -1;39174 -1;39252 -1;39330 -1;39421 -1;39499 -1;39590 -1;39681 -1;39786 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08806 B10560.0;21897 B10560.57;22803 B10560.5;24820 B10560.35;26811 B10560.6;26443 B10560.101;26877 B10560.7;28190 B10560.36;30803 B10560.8;28189 B10560.58;30584 B10560.13;34884 B10560.39;36850 B10560.99;36796 B10560.102;36888 B10560.15;37897 B10560.40;37958 B10560.16;32255 B10560.59;38146 B10560.100;35011 B10560.43;38182 B10560.22;37055 B10560.103;38722 B10560.23;37127 B10560.44;38747 B10560.24;39174 B10560.60;39252 B10560.29;39330 B10560.47;39421 B10560.30;39499 B10560.56;39590 B10560.31;39681 B10560.48;39786 B10560.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08803 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-756575) 67108864, degreeTerms% "08803 1;08805 -1;22543 -1;23004 -1;26576 -1;27036 -1;26752 -1;27090 -1;30915 -1;31059 -1;28189 -1;30584 -1;34884 -1;36850 -1;36796 -1;36888 -1;37897 -1;37958 -1;38283 -1;38338 -1;38823 -1;38866 -1;38902 -1;38945 -1;39017 -1;39108 -1;39174 -1;39252 -1;39330 -1;39421 -1;39499 -1;39590 -1;39681 -1;39786 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08805 B10560.0;22543 B10560.61;23004 B10560.9;26576 B10560.37;27036 B10560.10;26752 B10560.51;27090 B10560.11;30915 B10560.38;31059 B10560.12;28189 B10560.58;30584 B10560.13;34884 B10560.39;36850 B10560.99;36796 B10560.102;36888 B10560.15;37897 B10560.40;37958 B10560.16;38283 B10560.62;38338 B10560.25;38823 B10560.45;38866 B10560.26;38902 B10560.55;38945 B10560.27;39017 B10560.46;39108 B10560.28;39174 B10560.60;39252 B10560.29;39330 B10560.47;39421 B10560.30;39499 B10560.56;39590 B10560.31;39681 B10560.48;39786 B10560.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08803 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1296339) 67108864, degreeTerms% "08803 1;08804 -1;26514 -1;32082 -1;27635 -1;32265 -1;28478 -1;32642 -1;29754 -1;33227 -1;32255 -1;38146 -1;35011 -1;38182 -1;37055 -1;38722 -1;37127 -1;38747 -1;38283 -1;38338 -1;38823 -1;38866 -1;38902 -1;38945 -1;39017 -1;39108 -1;39174 -1;39252 -1;39330 -1;39421 -1;39499 -1;39590 -1;39681 -1;39786 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08804 B10560.0;26514 B10560.63;32082 B10560.17;27635 B10560.41;32265 B10560.18;28478 B10560.53;32642 B10560.19;29754 B10560.42;33227 B10560.20;32255 B10560.59;38146 B10560.100;35011 B10560.43;38182 B10560.22;37055 B10560.103;38722 B10560.23;37127 B10560.44;38747 B10560.24;38283 B10560.62;38338 B10560.25;38823 B10560.45;38866 B10560.26;38902 B10560.55;38945 B10560.27;39017 B10560.46;39108 B10560.28;39174 B10560.60;39252 B10560.29;39330 B10560.47;39421 B10560.30;39499 B10560.56;39590 B10560.31;39681 B10560.48;39786 B10560.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02807 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-50899) 4194304, degreeTerms% "02807 1;02808 -1;08816 -1;10067 -1;10450 -1;11272 -1;12596 -1;13147 -1;13630 -1;14059 -1;13610 -1;14611 -1;14698 -1;14902 -1;14696 -1;14900 -1;15134 -1;15296 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02808 B10560.67;08816 B10560.98;10067 B10560.88;12596 B10560.94;13147 B10560.104;10450 B10560.97;11272 B10560.90;13630 B10560.95;14059 B10560.91;13610 B10560.76;14611 B10560.77;14696 B10560.78;14900 B10560.79;14698 B10560.80;14902 B10560.105;15134 B10560.82;15296 B10560.83"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02807 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-268465) 16777216, degreeTerms% "02807 1;02816 -1;05695 -1;10067 -1;07875 -1;11272 -1;07874 -1;13147 -1;10734 -1;14059 -1;10064 -1;14611 -1;13146 -1;14902 -1;11269 -1;14900 -1;14058 -1;15296 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02816 B10560.67;05695 B10560.84;07874 B10560.106;07875 B10560.107;10734 B10560.87;10064 B10560.69;11269 B10560.71;13146 B10560.108;14058 B10560.75;10067 B10560.88;13147 B10560.104;11272 B10560.90;14059 B10560.91;14611 B10560.77;14900 B10560.79;14902 B10560.105;15296 B10560.83"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02807 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-5549) 2097152, degreeTerms% "02807 1;02811 -1;06434 -1;10450 -1;07875 -1;11272 -1;10222 -1;13630 -1;10734 -1;14059 -1;12594 -1;14698 -1;13146 -1;14902 -1;13629 -1;15134 -1;14058 -1;15296 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02811 B10560.67;06434 B10560.96;07875 B10560.107;10222 B10560.93;10734 B10560.87;12594 B10560.72;13146 B10560.108;13629 B10560.74;14058 B10560.75;10450 B10560.97;11272 B10560.90;13630 B10560.95;14059 B10560.91;14698 B10560.80;14902 B10560.105;15134 B10560.82;15296 B10560.83"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02807 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-273259) 67108864, degreeTerms% "02807 1;02812 -1;06433 -1;12596 -1;07874 -1;13147 -1;10222 -1;13630 -1;10734 -1;14059 -1;10447 -1;14696 -1;11269 -1;14900 -1;13629 -1;15134 -1;14058 -1;15296 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02812 B10560.109;06433 B10560.92;07874 B10560.106;10222 B10560.93;10734 B10560.87;10447 B10560.70;11269 B10560.71;13629 B10560.74;14058 B10560.75;12596 B10560.94;13147 B10560.104;13630 B10560.95;14059 B10560.91;14696 B10560.78;14900 B10560.79;15134 B10560.82;15296 B10560.83"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02807 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-244525) 16777216, degreeTerms% "02807 1;02809 -1;08812 -1;13610 -1;10064 -1;14611 -1;12594 -1;14698 -1;13146 -1;14902 -1;10447 -1;14696 -1;11269 -1;14900 -1;13629 -1;15134 -1;14058 -1;15296 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02809 B10560.109;08812 B10560.68;10064 B10560.69;10447 B10560.70;11269 B10560.71;12594 B10560.72;13146 B10560.108;13629 B10560.74;14058 B10560.75;13610 B10560.76;14611 B10560.77;14696 B10560.78;14900 B10560.79;14698 B10560.80;14902 B10560.105;15134 B10560.82;15296 B10560.83"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08810 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-736521) 33554432, degreeTerms% "08810 1;08816 -1;17809 -1;19585 -1;19643 -1;20978 -1;22791 -1;26812 -1;26881 -1;30804 -1;23005 -1;27039 -1;27095 -1;31062 -1;30563 -1;36845 -1;36892 -1;37959 -1;32084 -1;32268 -1;32647 -1;33230 -1;38148 -1;38184 -1;38724 -1;38750 -1;38340 -1;38867 -1;38946 -1;39109 -1;39253 -1;39422 -1;39591 -1;39787 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08816 B10560.0;17809 B10560.1;19585 B10560.2;19643 B10560.3;20978 B10560.4;22791 B10560.5;26812 B10560.6;26881 B10560.7;30804 B10560.8;23005 B10560.9;27039 B10560.10;27095 B10560.11;31062 B10560.12;30563 B10560.13;36845 B10560.14;36892 B10560.15;37959 B10560.16;32084 B10560.17;32268 B10560.18;32647 B10560.19;33230 B10560.20;38148 B10560.100;38184 B10560.22;38724 B10560.110;38750 B10560.24;38340 B10560.25;38867 B10560.111;38946 B10560.112;39109 B10560.28;39253 B10560.29;39422 B10560.30;39591 B10560.31;39787 B10560.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08810 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (187343) 33554432, degreeTerms% "08810 1;08815 -1;18165 -1;19585 -1;20066 -1;20978 -1;24803 -1;26812 -1;28192 -1;30804 -1;26577 -1;27039 -1;30917 -1;31062 -1;34866 -1;36845 -1;37899 -1;37959 -1;27637 -1;32268 -1;29757 -1;33230 -1;35004 -1;38184 -1;37130 -1;38750 -1;38824 -1;38867 -1;39018 -1;39109 -1;39331 -1;39422 -1;39682 -1;39787 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08815 B10560.0;18165 B10560.33;19585 B10560.2;20066 B10560.34;20978 B10560.4;24803 B10560.35;26812 B10560.6;28192 B10560.36;30804 B10560.8;26577 B10560.37;27039 B10560.10;30917 B10560.38;31062 B10560.12;34866 B10560.39;36845 B10560.14;37899 B10560.40;37959 B10560.16;27637 B10560.41;32268 B10560.18;29757 B10560.42;33230 B10560.20;35004 B10560.43;38184 B10560.22;37130 B10560.44;38750 B10560.24;38824 B10560.113;38867 B10560.111;39018 B10560.46;39109 B10560.28;39331 B10560.47;39422 B10560.30;39682 B10560.48;39787 B10560.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08810 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-409247) 33554432, degreeTerms% "08810 1;08814 -1;18519 -1;19643 -1;20066 -1;20978 -1;26447 -1;26881 -1;28192 -1;30804 -1;26757 -1;27095 -1;30917 -1;31062 -1;36800 -1;36892 -1;37899 -1;37959 -1;28483 -1;32647 -1;29757 -1;33230 -1;37057 -1;38724 -1;37130 -1;38750 -1;38903 -1;38946 -1;39018 -1;39109 -1;39500 -1;39591 -1;39682 -1;39787 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08814 B10560.0;18519 B10560.49;19643 B10560.3;20066 B10560.34;20978 B10560.4;26447 B10560.101;26881 B10560.7;28192 B10560.36;30804 B10560.8;26757 B10560.51;27095 B10560.11;30917 B10560.38;31062 B10560.12;36800 B10560.102;36892 B10560.15;37899 B10560.40;37959 B10560.16;28483 B10560.53;32647 B10560.19;29757 B10560.42;33230 B10560.20;37057 B10560.103;38724 B10560.110;37130 B10560.44;38750 B10560.24;38903 B10560.114;38946 B10560.112;39018 B10560.46;39109 B10560.28;39500 B10560.56;39591 B10560.31;39682 B10560.48;39787 B10560.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08810 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-25213) 67108864, degreeTerms% "08810 1;08813 -1;21872 -1;22791 -1;24803 -1;26812 -1;26447 -1;26881 -1;28192 -1;30804 -1;28153 -1;30563 -1;34866 -1;36845 -1;36800 -1;36892 -1;37899 -1;37959 -1;32216 -1;38148 -1;35004 -1;38184 -1;37057 -1;38724 -1;37130 -1;38750 -1;39175 -1;39253 -1;39331 -1;39422 -1;39500 -1;39591 -1;39682 -1;39787 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08813 B10560.0;21872 B10560.57;22791 B10560.5;24803 B10560.35;26812 B10560.6;26447 B10560.101;26881 B10560.7;28192 B10560.36;30804 B10560.8;28153 B10560.58;30563 B10560.13;34866 B10560.39;36845 B10560.14;36800 B10560.102;36892 B10560.15;37899 B10560.40;37959 B10560.16;32216 B10560.59;38148 B10560.100;35004 B10560.43;38184 B10560.22;37057 B10560.103;38724 B10560.110;37130 B10560.44;38750 B10560.24;39175 B10560.60;39253 B10560.29;39331 B10560.47;39422 B10560.30;39500 B10560.56;39591 B10560.31;39682 B10560.48;39787 B10560.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10576
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10592

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08810 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-41921) 8388608, degreeTerms% "08810 1;08812 -1;22544 -1;23005 -1;26577 -1;27039 -1;26757 -1;27095 -1;30917 -1;31062 -1;28153 -1;30563 -1;34866 -1;36845 -1;36800 -1;36892 -1;37899 -1;37959 -1;38284 -1;38340 -1;38824 -1;38867 -1;38903 -1;38946 -1;39018 -1;39109 -1;39175 -1;39253 -1;39331 -1;39422 -1;39500 -1;39591 -1;39682 -1;39787 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08812 B10560.0;22544 B10560.61;23005 B10560.9;26577 B10560.37;27039 B10560.10;26757 B10560.51;27095 B10560.11;30917 B10560.38;31062 B10560.12;28153 B10560.58;30563 B10560.13;34866 B10560.39;36845 B10560.14;36800 B10560.102;36892 B10560.15;37899 B10560.40;37959 B10560.16;38284 B10560.66;38340 B10560.25;38824 B10560.113;38867 B10560.111;38903 B10560.114;38946 B10560.112;39018 B10560.46;39109 B10560.28;39175 B10560.60;39253 B10560.29;39331 B10560.47;39422 B10560.30;39500 B10560.56;39591 B10560.31;39682 B10560.48;39787 B10560.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08810 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2309209) 67108864, degreeTerms% "08810 1;08811 -1;26515 -1;32084 -1;27637 -1;32268 -1;28483 -1;32647 -1;29757 -1;33230 -1;32216 -1;38148 -1;35004 -1;38184 -1;37057 -1;38724 -1;37130 -1;38750 -1;38284 -1;38340 -1;38824 -1;38867 -1;38903 -1;38946 -1;39018 -1;39109 -1;39175 -1;39253 -1;39331 -1;39422 -1;39500 -1;39591 -1;39682 -1;39787 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08811 B10560.0;26515 B10560.63;32084 B10560.17;27637 B10560.41;32268 B10560.18;28483 B10560.53;32647 B10560.19;29757 B10560.42;33230 B10560.20;32216 B10560.59;38148 B10560.100;35004 B10560.43;38184 B10560.22;37057 B10560.103;38724 B10560.110;37130 B10560.44;38750 B10560.24;38284 B10560.66;38340 B10560.25;38824 B10560.113;38867 B10560.111;38903 B10560.114;38946 B10560.112;39018 B10560.46;39109 B10560.28;39175 B10560.60;39253 B10560.29;39331 B10560.47;39422 B10560.30;39500 B10560.56;39591 B10560.31;39682 B10560.48;39787 B10560.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02843 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1522903) 67108864, degreeTerms% "02843 1;02845 -1;08823 -1;10081 -1;10457 -1;11278 -1;12610 -1;13160 -1;13644 -1;14072 -1;13510 -1;14613 -1;14705 -1;14909 -1;14728 -1;14963 -1;15147 -1;15309 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02845 B10560.67;08823 B10560.68;10081 B10560.69;10457 B10560.70;11278 B10560.71;12610 B10560.72;13160 B10560.73;13644 B10560.74;14072 B10560.75;13510 B10560.115;14613 B10560.116;14705 B10560.78;14909 B10560.79;14728 B10560.80;14963 B10560.105;15147 B10560.82;15309 B10560.83"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02843 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-149955) 16777216, degreeTerms% "02843 1;02857 -1;05708 -1;10081 -1;07888 -1;11278 -1;07918 -1;13160 -1;10754 -1;14072 -1;10065 -1;14613 -1;13196 -1;14909 -1;11308 -1;14963 -1;14116 -1;15309 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02857 B10560.67;05708 B10560.84;07888 B10560.85;07918 B10560.86;10754 B10560.87;10081 B10560.69;11278 B10560.71;13160 B10560.73;14072 B10560.75;10065 B10560.117;13196 B10560.89;11308 B10560.90;14116 B10560.91;14613 B10560.116;14909 B10560.79;14963 B10560.105;15309 B10560.83"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02843 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-86353) 33554432, degreeTerms% "02843 1;02852 -1;06448 -1;10457 -1;07888 -1;11278 -1;10235 -1;13644 -1;10754 -1;14072 -1;12651 -1;14705 -1;13196 -1;14909 -1;13669 -1;15147 -1;14116 -1;15309 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02852 B10560.67;06448 B10560.92;07888 B10560.85;10235 B10560.93;10754 B10560.87;10457 B10560.70;11278 B10560.71;13644 B10560.74;14072 B10560.75;12651 B10560.94;13196 B10560.89;13669 B10560.95;14116 B10560.91;14705 B10560.78;14909 B10560.79;15147 B10560.82;15309 B10560.83"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02843 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-643261) 8388608, degreeTerms% "02843 1;02848 -1;06594 -1;12610 -1;07918 -1;13160 -1;10235 -1;13644 -1;10754 -1;14072 -1;10629 -1;14728 -1;11308 -1;14963 -1;13669 -1;15147 -1;14116 -1;15309 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02848 B10560.67;06594 B10560.96;07918 B10560.86;10235 B10560.93;10754 B10560.87;12610 B10560.72;13160 B10560.73;13644 B10560.74;14072 B10560.75;10629 B10560.97;11308 B10560.90;13669 B10560.95;14116 B10560.91;14728 B10560.80;14963 B10560.105;15147 B10560.82;15309 B10560.83"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02843 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-116533) 33554432, degreeTerms% "02843 1;02844 -1;08686 -1;13510 -1;10065 -1;14613 -1;12651 -1;14705 -1;13196 -1;14909 -1;10629 -1;14728 -1;11308 -1;14963 -1;13669 -1;15147 -1;14116 -1;15309 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02844 B10560.67;08686 B10560.98;10065 B10560.117;12651 B10560.94;13196 B10560.89;10629 B10560.97;11308 B10560.90;13669 B10560.95;14116 B10560.91;13510 B10560.115;14613 B10560.116;14705 B10560.78;14909 B10560.79;14728 B10560.80;14963 B10560.105;15147 B10560.82;15309 B10560.83"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08817 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-541905) 67108864, degreeTerms% "08817 1;08823 -1;17810 -1;19586 -1;19644 -1;20979 -1;22804 -1;26814 -1;26882 -1;30805 -1;22992 -1;27037 -1;27094 -1;31061 -1;30578 -1;36851 -1;36893 -1;37960 -1;32085 -1;32269 -1;32648 -1;33231 -1;38149 -1;38185 -1;38725 -1;38751 -1;38339 -1;38867 -1;38947 -1;39110 -1;39254 -1;39423 -1;39592 -1;39788 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08823 B10560.0;17810 B10560.1;19586 B10560.2;19644 B10560.3;20979 B10560.4;22804 B10560.5;26814 B10560.6;26882 B10560.7;30805 B10560.8;22992 B10560.9;27037 B10560.10;27094 B10560.11;31061 B10560.12;30578 B10560.13;36851 B10560.14;36893 B10560.15;37960 B10560.16;32085 B10560.17;32269 B10560.18;32648 B10560.19;33231 B10560.20;38149 B10560.100;38185 B10560.22;38725 B10560.110;38751 B10560.24;38339 B10560.25;38867 B10560.26;38947 B10560.112;39110 B10560.28;39254 B10560.29;39423 B10560.30;39592 B10560.31;39788 B10560.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08817 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-496215) 67108864, degreeTerms% "08817 1;08822 -1;18166 -1;19586 -1;20067 -1;20979 -1;24821 -1;26814 -1;28194 -1;30805 -1;26570 -1;27037 -1;30916 -1;31061 -1;34873 -1;36851 -1;37900 -1;37960 -1;27639 -1;32269 -1;29758 -1;33231 -1;35012 -1;38185 -1;37131 -1;38751 -1;38824 -1;38867 -1;39019 -1;39110 -1;39332 -1;39423 -1;39683 -1;39788 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08822 B10560.0;18166 B10560.33;19586 B10560.2;20067 B10560.34;20979 B10560.4;24821 B10560.35;26814 B10560.6;28194 B10560.36;30805 B10560.8;26570 B10560.37;27037 B10560.10;30916 B10560.38;31061 B10560.12;34873 B10560.39;36851 B10560.14;37900 B10560.40;37960 B10560.16;27639 B10560.41;32269 B10560.18;29758 B10560.42;33231 B10560.20;35012 B10560.43;38185 B10560.22;37131 B10560.44;38751 B10560.24;38824 B10560.45;38867 B10560.26;39019 B10560.46;39110 B10560.28;39332 B10560.47;39423 B10560.30;39683 B10560.48;39788 B10560.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08817 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2264881) 67108864, degreeTerms% "08817 1;08821 -1;18520 -1;19644 -1;20067 -1;20979 -1;26448 -1;26882 -1;28194 -1;30805 -1;26755 -1;27094 -1;30916 -1;31061 -1;36801 -1;36893 -1;37900 -1;37960 -1;28484 -1;32648 -1;29758 -1;33231 -1;37058 -1;38725 -1;37131 -1;38751 -1;38904 -1;38947 -1;39019 -1;39110 -1;39501 -1;39592 -1;39683 -1;39788 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08821 B10560.0;18520 B10560.49;19644 B10560.3;20067 B10560.34;20979 B10560.4;26448 B10560.101;26882 B10560.7;28194 B10560.36;30805 B10560.8;26755 B10560.51;27094 B10560.11;30916 B10560.38;31061 B10560.12;36801 B10560.102;36893 B10560.15;37900 B10560.40;37960 B10560.16;28484 B10560.53;32648 B10560.19;29758 B10560.42;33231 B10560.20;37058 B10560.103;38725 B10560.110;37131 B10560.44;38751 B10560.24;38904 B10560.114;38947 B10560.112;39019 B10560.46;39110 B10560.28;39501 B10560.56;39592 B10560.31;39683 B10560.48;39788 B10560.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08817 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3223587) 67108864, degreeTerms% "08817 1;08820 -1;21898 -1;22804 -1;24821 -1;26814 -1;26448 -1;26882 -1;28194 -1;30805 -1;28174 -1;30578 -1;34873 -1;36851 -1;36801 -1;36893 -1;37900 -1;37960 -1;32256 -1;38149 -1;35012 -1;38185 -1;37058 -1;38725 -1;37131 -1;38751 -1;39176 -1;39254 -1;39332 -1;39423 -1;39501 -1;39592 -1;39683 -1;39788 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08820 B10560.0;21898 B10560.57;22804 B10560.5;24821 B10560.35;26814 B10560.6;26448 B10560.101;26882 B10560.7;28194 B10560.36;30805 B10560.8;28174 B10560.58;30578 B10560.13;34873 B10560.39;36851 B10560.14;36801 B10560.102;36893 B10560.15;37900 B10560.40;37960 B10560.16;32256 B10560.59;38149 B10560.100;35012 B10560.43;38185 B10560.22;37058 B10560.103;38725 B10560.110;37131 B10560.44;38751 B10560.24;39176 B10560.60;39254 B10560.29;39332 B10560.47;39423 B10560.30;39501 B10560.56;39592 B10560.31;39683 B10560.48;39788 B10560.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08817 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-794445) 67108864, degreeTerms% "08817 1;08819 -1;22529 -1;22992 -1;26570 -1;27037 -1;26755 -1;27094 -1;30916 -1;31061 -1;28174 -1;30578 -1;34873 -1;36851 -1;36801 -1;36893 -1;37900 -1;37960 -1;38263 -1;38339 -1;38824 -1;38867 -1;38904 -1;38947 -1;39019 -1;39110 -1;39176 -1;39254 -1;39332 -1;39423 -1;39501 -1;39592 -1;39683 -1;39788 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08819 B10560.0;22529 B10560.65;22992 B10560.9;26570 B10560.37;27037 B10560.10;26755 B10560.51;27094 B10560.11;30916 B10560.38;31061 B10560.12;28174 B10560.58;30578 B10560.13;34873 B10560.39;36851 B10560.14;36801 B10560.102;36893 B10560.15;37900 B10560.40;37960 B10560.16;38263 B10560.66;38339 B10560.25;38824 B10560.45;38867 B10560.26;38904 B10560.114;38947 B10560.112;39019 B10560.46;39110 B10560.28;39176 B10560.60;39254 B10560.29;39332 B10560.47;39423 B10560.30;39501 B10560.56;39592 B10560.31;39683 B10560.48;39788 B10560.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08817 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2515523) 67108864, degreeTerms% "08817 1;08818 -1;26517 -1;32085 -1;27639 -1;32269 -1;28484 -1;32648 -1;29758 -1;33231 -1;32256 -1;38149 -1;35012 -1;38185 -1;37058 -1;38725 -1;37131 -1;38751 -1;38263 -1;38339 -1;38824 -1;38867 -1;38904 -1;38947 -1;39019 -1;39110 -1;39176 -1;39254 -1;39332 -1;39423 -1;39501 -1;39592 -1;39683 -1;39788 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08818 B10560.0;26517 B10560.63;32085 B10560.17;27639 B10560.41;32269 B10560.18;28484 B10560.53;32648 B10560.19;29758 B10560.42;33231 B10560.20;32256 B10560.59;38149 B10560.100;35012 B10560.43;38185 B10560.22;37058 B10560.103;38725 B10560.110;37131 B10560.44;38751 B10560.24;38263 B10560.66;38339 B10560.25;38824 B10560.45;38867 B10560.26;38904 B10560.114;38947 B10560.112;39019 B10560.46;39110 B10560.28;39176 B10560.60;39254 B10560.29;39332 B10560.47;39423 B10560.30;39501 B10560.56;39592 B10560.31;39683 B10560.48;39788 B10560.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02864 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-85103) 8388608, degreeTerms% "02864 1;02866 -1;08830 -1;10088 -1;10422 -1;11285 -1;12617 -1;13166 -1;13631 -1;14078 -1;13617 -1;14618 -1;14706 -1;14923 -1;14795 -1;14996 -1;15178 -1;15340 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02866 B10560.67;08830 B10560.68;10088 B10560.69;10422 B10560.70;11285 B10560.71;12617 B10560.72;13166 B10560.73;13631 B10560.118;14078 B10560.75;13617 B10560.76;14618 B10560.77;14706 B10560.119;14923 B10560.79;14795 B10560.80;14996 B10560.81;15178 B10560.82;15340 B10560.83"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02864 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-798757) 67108864, degreeTerms% "02864 1;02878 -1;05722 -1;10088 -1;07894 -1;11285 -1;07931 -1;13166 -1;10761 -1;14078 -1;10125 -1;14618 -1;13209 -1;14923 -1;11361 -1;14996 -1;14130 -1;15340 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02878 B10560.67;05722 B10560.84;07894 B10560.85;07931 B10560.86;10761 B10560.87;10088 B10560.69;11285 B10560.71;13166 B10560.73;14078 B10560.75;10125 B10560.88;13209 B10560.89;11361 B10560.90;14130 B10560.91;14618 B10560.77;14923 B10560.79;14996 B10560.81;15340 B10560.83"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02864 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1135083) 33554432, degreeTerms% "02864 1;02873 -1;06413 -1;10422 -1;07894 -1;11285 -1;10223 -1;13631 -1;10761 -1;14078 -1;12652 -1;14706 -1;13209 -1;14923 -1;13683 -1;15178 -1;14130 -1;15340 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02873 B10560.67;06413 B10560.92;07894 B10560.85;10223 B10560.120;10761 B10560.87;10422 B10560.70;11285 B10560.71;13631 B10560.118;14078 B10560.75;12652 B10560.121;13209 B10560.89;13683 B10560.95;14130 B10560.91;14706 B10560.119;14923 B10560.79;15178 B10560.82;15340 B10560.83"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows10592
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10608

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02864 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-374315) 33554432, degreeTerms% "02864 1;02869 -1;06482 -1;12617 -1;07931 -1;13166 -1;10223 -1;13631 -1;10761 -1;14078 -1;10503 -1;14795 -1;11361 -1;14996 -1;13683 -1;15178 -1;14130 -1;15340 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02869 B10560.67;06482 B10560.96;07931 B10560.86;10223 B10560.120;10761 B10560.87;12617 B10560.72;13166 B10560.73;13631 B10560.118;14078 B10560.75;10503 B10560.97;11361 B10560.90;13683 B10560.95;14130 B10560.91;14795 B10560.80;14996 B10560.81;15178 B10560.82;15340 B10560.83"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02864 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-406111) 33554432, degreeTerms% "02864 1;02865 -1;08854 -1;13617 -1;10125 -1;14618 -1;12652 -1;14706 -1;13209 -1;14923 -1;10503 -1;14795 -1;11361 -1;14996 -1;13683 -1;15178 -1;14130 -1;15340 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02865 B10560.67;08854 B10560.98;10125 B10560.88;12652 B10560.121;13209 B10560.89;10503 B10560.97;11361 B10560.90;13683 B10560.95;14130 B10560.91;13617 B10560.76;14618 B10560.77;14706 B10560.119;14923 B10560.79;14795 B10560.80;14996 B10560.81;15178 B10560.82;15340 B10560.83"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08824 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (813819) 67108864, degreeTerms% "08824 1;08830 -1;17811 -1;19588 -1;19640 -1;20980 -1;22796 -1;26815 -1;26878 -1;30806 -1;23006 -1;27041 -1;27093 -1;31065 -1;30569 -1;36854 -1;36890 -1;37964 -1;32086 -1;32270 -1;32644 -1;33233 -1;38150 -1;38186 -1;38724 -1;38753 -1;38342 -1;38868 -1;38947 -1;39111 -1;39255 -1;39424 -1;39593 -1;39789 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08830 B10560.0;17811 B10560.1;19588 B10560.2;19640 B10560.3;20980 B10560.4;22796 B10560.5;26815 B10560.6;26878 B10560.7;30806 B10560.8;23006 B10560.9;27041 B10560.10;27093 B10560.11;31065 B10560.12;30569 B10560.13;36854 B10560.99;36890 B10560.15;37964 B10560.16;32086 B10560.17;32270 B10560.18;32644 B10560.19;33233 B10560.20;38150 B10560.100;38186 B10560.22;38724 B10560.23;38753 B10560.24;38342 B10560.25;38868 B10560.111;38947 B10560.27;39111 B10560.28;39255 B10560.29;39424 B10560.30;39593 B10560.31;39789 B10560.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08824 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-993919) 67108864, degreeTerms% "08824 1;08829 -1;18170 -1;19588 -1;20068 -1;20980 -1;24824 -1;26815 -1;28195 -1;30806 -1;26581 -1;27041 -1;30919 -1;31065 -1;34887 -1;36854 -1;37902 -1;37964 -1;27640 -1;32270 -1;29760 -1;33233 -1;35014 -1;38186 -1;37133 -1;38753 -1;38825 -1;38868 -1;39020 -1;39111 -1;39333 -1;39424 -1;39684 -1;39789 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08829 B10560.0;18170 B10560.33;19588 B10560.2;20068 B10560.34;20980 B10560.4;24824 B10560.35;26815 B10560.6;28195 B10560.36;30806 B10560.8;26581 B10560.37;27041 B10560.10;30919 B10560.38;31065 B10560.12;34887 B10560.39;36854 B10560.99;37902 B10560.40;37964 B10560.16;27640 B10560.41;32270 B10560.18;29760 B10560.42;33233 B10560.20;35014 B10560.43;38186 B10560.22;37133 B10560.44;38753 B10560.24;38825 B10560.113;38868 B10560.111;39020 B10560.46;39111 B10560.28;39333 B10560.47;39424 B10560.30;39684 B10560.48;39789 B10560.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08824 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2426649) 67108864, degreeTerms% "08824 1;08828 -1;18513 -1;19640 -1;20068 -1;20980 -1;26444 -1;26878 -1;28195 -1;30806 -1;26753 -1;27093 -1;30919 -1;31065 -1;36798 -1;36890 -1;37902 -1;37964 -1;28479 -1;32644 -1;29760 -1;33233 -1;37057 -1;38724 -1;37133 -1;38753 -1;38904 -1;38947 -1;39020 -1;39111 -1;39502 -1;39593 -1;39684 -1;39789 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08828 B10560.0;18513 B10560.49;19640 B10560.3;20068 B10560.34;20980 B10560.4;26444 B10560.101;26878 B10560.7;28195 B10560.36;30806 B10560.8;26753 B10560.51;27093 B10560.11;30919 B10560.38;31065 B10560.12;36798 B10560.102;36890 B10560.15;37902 B10560.40;37964 B10560.16;28479 B10560.53;32644 B10560.19;29760 B10560.42;33233 B10560.20;37057 B10560.54;38724 B10560.23;37133 B10560.44;38753 B10560.24;38904 B10560.55;38947 B10560.27;39020 B10560.46;39111 B10560.28;39502 B10560.56;39593 B10560.31;39684 B10560.48;39789 B10560.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08824 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1079043) 33554432, degreeTerms% "08824 1;08827 -1;21879 -1;22796 -1;24824 -1;26815 -1;26444 -1;26878 -1;28195 -1;30806 -1;28161 -1;30569 -1;34887 -1;36854 -1;36798 -1;36890 -1;37902 -1;37964 -1;32225 -1;38150 -1;35014 -1;38186 -1;37057 -1;38724 -1;37133 -1;38753 -1;39177 -1;39255 -1;39333 -1;39424 -1;39502 -1;39593 -1;39684 -1;39789 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08827 B10560.0;21879 B10560.57;22796 B10560.5;24824 B10560.35;26815 B10560.6;26444 B10560.101;26878 B10560.7;28195 B10560.36;30806 B10560.8;28161 B10560.58;30569 B10560.13;34887 B10560.39;36854 B10560.99;36798 B10560.102;36890 B10560.15;37902 B10560.40;37964 B10560.16;32225 B10560.59;38150 B10560.100;35014 B10560.43;38186 B10560.22;37057 B10560.54;38724 B10560.23;37133 B10560.44;38753 B10560.24;39177 B10560.60;39255 B10560.29;39333 B10560.47;39424 B10560.30;39502 B10560.56;39593 B10560.31;39684 B10560.48;39789 B10560.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08824 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-111861) 8388608, degreeTerms% "08824 1;08826 -1;22545 -1;23006 -1;26581 -1;27041 -1;26753 -1;27093 -1;30919 -1;31065 -1;28161 -1;30569 -1;34887 -1;36854 -1;36798 -1;36890 -1;37902 -1;37964 -1;38285 -1;38342 -1;38825 -1;38868 -1;38904 -1;38947 -1;39020 -1;39111 -1;39177 -1;39255 -1;39333 -1;39424 -1;39502 -1;39593 -1;39684 -1;39789 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08826 B10560.0;22545 B10560.61;23006 B10560.9;26581 B10560.37;27041 B10560.10;26753 B10560.51;27093 B10560.11;30919 B10560.38;31065 B10560.12;28161 B10560.58;30569 B10560.13;34887 B10560.39;36854 B10560.99;36798 B10560.102;36890 B10560.15;37902 B10560.40;37964 B10560.16;38285 B10560.62;38342 B10560.25;38825 B10560.113;38868 B10560.111;38904 B10560.55;38947 B10560.27;39020 B10560.46;39111 B10560.28;39177 B10560.60;39255 B10560.29;39333 B10560.47;39424 B10560.30;39502 B10560.56;39593 B10560.31;39684 B10560.48;39789 B10560.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08824 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-986871) 67108864, degreeTerms% "08824 1;08825 -1;26518 -1;32086 -1;27640 -1;32270 -1;28479 -1;32644 -1;29760 -1;33233 -1;32225 -1;38150 -1;35014 -1;38186 -1;37057 -1;38724 -1;37133 -1;38753 -1;38285 -1;38342 -1;38825 -1;38868 -1;38904 -1;38947 -1;39020 -1;39111 -1;39177 -1;39255 -1;39333 -1;39424 -1;39502 -1;39593 -1;39684 -1;39789 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08825 B10560.0;26518 B10560.63;32086 B10560.17;27640 B10560.41;32270 B10560.18;28479 B10560.53;32644 B10560.19;29760 B10560.42;33233 B10560.20;32225 B10560.59;38150 B10560.100;35014 B10560.43;38186 B10560.22;37057 B10560.54;38724 B10560.23;37133 B10560.44;38753 B10560.24;38285 B10560.62;38342 B10560.25;38825 B10560.113;38868 B10560.111;38904 B10560.55;38947 B10560.27;39020 B10560.46;39111 B10560.28;39177 B10560.60;39255 B10560.29;39333 B10560.47;39424 B10560.30;39502 B10560.56;39593 B10560.31;39684 B10560.48;39789 B10560.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02885 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1571041) 67108864, degreeTerms% "02885 1;02887 -1;08837 -1;10095 -1;10436 -1;11291 -1;12624 -1;13172 -1;13645 -1;14085 -1;13557 -1;14619 -1;14699 -1;14930 -1;14820 -1;15010 -1;15185 -1;15347 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02887 B10560.67;08837 B10560.68;10095 B10560.69;10436 B10560.70;11291 B10560.71;12624 B10560.72;13172 B10560.73;13645 B10560.118;14085 B10560.75;13557 B10560.115;14619 B10560.122;14699 B10560.119;14930 B10560.79;14820 B10560.80;15010 B10560.81;15185 B10560.82;15347 B10560.83"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02885 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-196789) 33554432, degreeTerms% "02885 1;02899 -1;05729 -1;10095 -1;07901 -1;11291 -1;07944 -1;13172 -1;10775 -1;14085 -1;10126 -1;14619 -1;13221 -1;14930 -1;11382 -1;15010 -1;14158 -1;15347 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02899 B10560.67;05729 B10560.84;07901 B10560.85;07944 B10560.86;10775 B10560.87;10095 B10560.69;11291 B10560.71;13172 B10560.73;14085 B10560.75;10126 B10560.117;13221 B10560.89;11382 B10560.90;14158 B10560.91;14619 B10560.122;14930 B10560.79;15010 B10560.81;15347 B10560.83"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02885 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-266697) 33554432, degreeTerms% "02885 1;02894 -1;06420 -1;10436 -1;07901 -1;11291 -1;10236 -1;13645 -1;10775 -1;14085 -1;12595 -1;14699 -1;13221 -1;14930 -1;13709 -1;15185 -1;14158 -1;15347 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02894 B10560.67;06420 B10560.92;07901 B10560.85;10236 B10560.120;10775 B10560.87;10436 B10560.70;11291 B10560.71;13645 B10560.118;14085 B10560.75;12595 B10560.121;13221 B10560.89;13709 B10560.95;14158 B10560.91;14699 B10560.119;14930 B10560.79;15185 B10560.82;15347 B10560.83"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02885 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-4309019) 67108864, degreeTerms% "02885 1;02890 -1;06608 -1;12624 -1;07944 -1;13172 -1;10236 -1;13645 -1;10775 -1;14085 -1;10671 -1;14820 -1;11382 -1;15010 -1;13709 -1;15185 -1;14158 -1;15347 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02890 B10560.67;06608 B10560.96;07944 B10560.86;10236 B10560.120;10775 B10560.87;12624 B10560.72;13172 B10560.73;13645 B10560.118;14085 B10560.75;10671 B10560.97;11382 B10560.90;13709 B10560.95;14158 B10560.91;14820 B10560.80;15010 B10560.81;15185 B10560.82;15347 B10560.83"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02885 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-40153) 2097152, degreeTerms% "02885 1;02886 -1;08735 -1;13557 -1;10126 -1;14619 -1;12595 -1;14699 -1;13221 -1;14930 -1;10671 -1;14820 -1;11382 -1;15010 -1;13709 -1;15185 -1;14158 -1;15347 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02886 B10560.67;08735 B10560.98;10126 B10560.117;12595 B10560.121;13221 B10560.89;10671 B10560.97;11382 B10560.90;13709 B10560.95;14158 B10560.91;13557 B10560.115;14619 B10560.122;14699 B10560.119;14930 B10560.79;14820 B10560.80;15010 B10560.81;15185 B10560.82;15347 B10560.83"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08831 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-329957) 8388608, degreeTerms% "08831 1;08837 -1;17812 -1;19589 -1;19641 -1;20981 -1;22805 -1;26816 -1;26880 -1;30807 -1;22997 -1;27040 -1;27091 -1;31064 -1;30581 -1;36855 -1;36891 -1;37965 -1;32087 -1;32271 -1;32645 -1;33234 -1;38151 -1;38187 -1;38725 -1;38754 -1;38341 -1;38868 -1;38946 -1;39112 -1;39256 -1;39425 -1;39594 -1;39790 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08837 B10560.0;17812 B10560.1;19589 B10560.2;19641 B10560.3;20981 B10560.4;22805 B10560.5;26816 B10560.6;26880 B10560.7;30807 B10560.8;22997 B10560.9;27040 B10560.10;27091 B10560.11;31064 B10560.12;30581 B10560.13;36855 B10560.99;36891 B10560.15;37965 B10560.16;32087 B10560.17;32271 B10560.18;32645 B10560.19;33234 B10560.20;38151 B10560.100;38187 B10560.22;38725 B10560.23;38754 B10560.24;38341 B10560.25;38868 B10560.26;38946 B10560.27;39112 B10560.28;39256 B10560.29;39425 B10560.30;39594 B10560.31;39790 B10560.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08831 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1192901) 67108864, degreeTerms% "08831 1;08836 -1;18171 -1;19589 -1;20069 -1;20981 -1;24827 -1;26816 -1;28197 -1;30807 -1;26579 -1;27040 -1;30918 -1;31064 -1;34889 -1;36855 -1;37903 -1;37965 -1;27641 -1;32271 -1;29761 -1;33234 -1;35017 -1;38187 -1;37134 -1;38754 -1;38825 -1;38868 -1;39021 -1;39112 -1;39334 -1;39425 -1;39685 -1;39790 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08836 B10560.0;18171 B10560.33;19589 B10560.2;20069 B10560.34;20981 B10560.4;24827 B10560.35;26816 B10560.6;28197 B10560.36;30807 B10560.8;26579 B10560.37;27040 B10560.10;30918 B10560.38;31064 B10560.12;34889 B10560.39;36855 B10560.99;37903 B10560.40;37965 B10560.16;27641 B10560.41;32271 B10560.18;29761 B10560.42;33234 B10560.20;35017 B10560.43;38187 B10560.22;37134 B10560.44;38754 B10560.24;38825 B10560.45;38868 B10560.26;39021 B10560.46;39112 B10560.28;39334 B10560.47;39425 B10560.30;39685 B10560.48;39790 B10560.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08831 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-48473) 1048576, degreeTerms% "08831 1;08835 -1;18514 -1;19641 -1;20069 -1;20981 -1;26446 -1;26880 -1;28197 -1;30807 -1;26746 -1;27091 -1;30918 -1;31064 -1;36799 -1;36891 -1;37903 -1;37965 -1;28481 -1;32645 -1;29761 -1;33234 -1;37058 -1;38725 -1;37134 -1;38754 -1;38903 -1;38946 -1;39021 -1;39112 -1;39503 -1;39594 -1;39685 -1;39790 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08835 B10560.0;18514 B10560.49;19641 B10560.3;20069 B10560.34;20981 B10560.4;26446 B10560.101;26880 B10560.7;28197 B10560.36;30807 B10560.8;26746 B10560.51;27091 B10560.11;30918 B10560.38;31064 B10560.12;36799 B10560.102;36891 B10560.15;37903 B10560.40;37965 B10560.16;28481 B10560.53;32645 B10560.19;29761 B10560.42;33234 B10560.20;37058 B10560.54;38725 B10560.23;37134 B10560.44;38754 B10560.24;38903 B10560.55;38946 B10560.27;39021 B10560.46;39112 B10560.28;39503 B10560.56;39594 B10560.31;39685 B10560.48;39790 B10560.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10608
end
