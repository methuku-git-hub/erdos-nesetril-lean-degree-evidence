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
namespace EN.Certificate.ReplayDegreeRows.Rows10624

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08831 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1709001) 67108864, degreeTerms% "08831 1;08834 -1;21899 -1;22805 -1;24827 -1;26816 -1;26446 -1;26880 -1;28197 -1;30807 -1;28179 -1;30581 -1;34889 -1;36855 -1;36799 -1;36891 -1;37903 -1;37965 -1;32258 -1;38151 -1;35017 -1;38187 -1;37058 -1;38725 -1;37134 -1;38754 -1;39178 -1;39256 -1;39334 -1;39425 -1;39503 -1;39594 -1;39685 -1;39790 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08834 B10560.0;21899 B10560.57;22805 B10560.5;24827 B10560.35;26816 B10560.6;26446 B10560.101;26880 B10560.7;28197 B10560.36;30807 B10560.8;28179 B10560.58;30581 B10560.13;34889 B10560.39;36855 B10560.99;36799 B10560.102;36891 B10560.15;37903 B10560.40;37965 B10560.16;32258 B10560.59;38151 B10560.100;35017 B10560.43;38187 B10560.22;37058 B10560.54;38725 B10560.23;37134 B10560.44;38754 B10560.24;39178 B10560.60;39256 B10560.29;39334 B10560.47;39425 B10560.30;39503 B10560.56;39594 B10560.31;39685 B10560.48;39790 B10560.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08831 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1253701) 67108864, degreeTerms% "08831 1;08833 -1;22536 -1;22997 -1;26579 -1;27040 -1;26746 -1;27091 -1;30918 -1;31064 -1;28179 -1;30581 -1;34889 -1;36855 -1;36799 -1;36891 -1;37903 -1;37965 -1;38271 -1;38341 -1;38825 -1;38868 -1;38903 -1;38946 -1;39021 -1;39112 -1;39178 -1;39256 -1;39334 -1;39425 -1;39503 -1;39594 -1;39685 -1;39790 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08833 B10560.0;22536 B10560.65;22997 B10560.9;26579 B10560.37;27040 B10560.10;26746 B10560.51;27091 B10560.11;30918 B10560.38;31064 B10560.12;28179 B10560.58;30581 B10560.13;34889 B10560.39;36855 B10560.99;36799 B10560.102;36891 B10560.15;37903 B10560.40;37965 B10560.16;38271 B10560.66;38341 B10560.25;38825 B10560.45;38868 B10560.26;38903 B10560.55;38946 B10560.27;39021 B10560.46;39112 B10560.28;39178 B10560.60;39256 B10560.29;39334 B10560.47;39425 B10560.30;39503 B10560.56;39594 B10560.31;39685 B10560.48;39790 B10560.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08831 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2738897) 67108864, degreeTerms% "08831 1;08832 -1;26519 -1;32087 -1;27641 -1;32271 -1;28481 -1;32645 -1;29761 -1;33234 -1;32258 -1;38151 -1;35017 -1;38187 -1;37058 -1;38725 -1;37134 -1;38754 -1;38271 -1;38341 -1;38825 -1;38868 -1;38903 -1;38946 -1;39021 -1;39112 -1;39178 -1;39256 -1;39334 -1;39425 -1;39503 -1;39594 -1;39685 -1;39790 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08832 B10560.0;26519 B10560.63;32087 B10560.17;27641 B10560.41;32271 B10560.18;28481 B10560.53;32645 B10560.19;29761 B10560.42;33234 B10560.20;32258 B10560.59;38151 B10560.100;35017 B10560.43;38187 B10560.22;37058 B10560.54;38725 B10560.23;37134 B10560.44;38754 B10560.24;38271 B10560.66;38341 B10560.25;38825 B10560.45;38868 B10560.26;38903 B10560.55;38946 B10560.27;39021 B10560.46;39112 B10560.28;39178 B10560.60;39256 B10560.29;39334 B10560.47;39425 B10560.30;39503 B10560.56;39594 B10560.31;39685 B10560.48;39790 B10560.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02786 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-260807) 33554432, degreeTerms% "02786 1;02787 -1;08844 -1;10115 -1;10660 -1;11344 -1;12648 -1;13191 -1;13663 -1;14104 -1;13604 -1;14601 -1;14783 -1;14957 -1;14685 -1;14881 -1;15127 -1;15289 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02787 B10560.67;08844 B10560.98;10115 B10560.88;12648 B10560.94;13191 B10560.104;10660 B10560.97;11344 B10560.90;13663 B10560.95;14104 B10560.91;13604 B10560.76;14601 B10560.77;14685 B10560.78;14881 B10560.79;14783 B10560.80;14957 B10560.81;15127 B10560.82;15289 B10560.83"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02786 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-362395) 67108864, degreeTerms% "02786 1;02801 -1;05688 -1;10115 -1;07913 -1;11344 -1;07868 -1;13191 -1;10727 -1;14104 -1;10052 -1;14601 -1;13140 -1;14957 -1;11257 -1;14881 -1;14052 -1;15289 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02801 B10560.67;05688 B10560.84;07868 B10560.106;07913 B10560.107;10727 B10560.87;10052 B10560.69;11257 B10560.71;13140 B10560.108;14052 B10560.75;10115 B10560.88;13191 B10560.104;11344 B10560.90;14104 B10560.91;14601 B10560.77;14881 B10560.79;14957 B10560.81;15289 B10560.83"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02786 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-132621) 67108864, degreeTerms% "02786 1;02792 -1;06588 -1;10660 -1;07913 -1;11344 -1;10217 -1;13663 -1;10727 -1;14104 -1;12587 -1;14783 -1;13140 -1;14957 -1;13624 -1;15127 -1;14052 -1;15289 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02792 B10560.67;06588 B10560.96;07913 B10560.107;10217 B10560.93;10727 B10560.87;12587 B10560.72;13140 B10560.108;13624 B10560.74;14052 B10560.75;10660 B10560.97;11344 B10560.90;13663 B10560.95;14104 B10560.91;14783 B10560.80;14957 B10560.81;15127 B10560.82;15289 B10560.83"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02786 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-437257) 67108864, degreeTerms% "02786 1;02796 -1;06405 -1;12648 -1;07868 -1;13191 -1;10217 -1;13663 -1;10727 -1;14104 -1;10412 -1;14685 -1;11257 -1;14881 -1;13624 -1;15127 -1;14052 -1;15289 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02796 B10560.67;06405 B10560.92;07868 B10560.106;10217 B10560.93;10727 B10560.87;10412 B10560.70;11257 B10560.71;13624 B10560.74;14052 B10560.75;12648 B10560.94;13191 B10560.104;13663 B10560.95;14104 B10560.91;14685 B10560.78;14881 B10560.79;15127 B10560.82;15289 B10560.83"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02786 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-814255) 33554432, degreeTerms% "02786 1;02789 -1;08805 -1;13604 -1;10052 -1;14601 -1;12587 -1;14783 -1;13140 -1;14957 -1;10412 -1;14685 -1;11257 -1;14881 -1;13624 -1;15127 -1;14052 -1;15289 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02789 B10560.67;08805 B10560.68;10052 B10560.69;10412 B10560.70;11257 B10560.71;12587 B10560.72;13140 B10560.108;13624 B10560.74;14052 B10560.75;13604 B10560.76;14601 B10560.77;14685 B10560.78;14881 B10560.79;14783 B10560.80;14957 B10560.81;15127 B10560.82;15289 B10560.83"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08838 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-876031) 67108864, degreeTerms% "08838 1;08844 -1;17813 -1;19590 -1;19657 -1;20982 -1;22788 -1;26818 -1;26899 -1;30809 -1;23007 -1;27043 -1;27115 -1;31080 -1;30557 -1;36842 -1;36903 -1;37966 -1;32099 -1;32295 -1;32687 -1;33260 -1;38162 -1;38202 -1;38735 -1;38776 -1;38347 -1;38869 -1;38948 -1;39113 -1;39257 -1;39426 -1;39595 -1;39791 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08844 B10560.0;17813 B10560.1;19590 B10560.2;19657 B10560.3;20982 B10560.4;22788 B10560.5;26818 B10560.6;26899 B10560.7;30809 B10560.8;23007 B10560.9;27043 B10560.123;27115 B10560.11;31080 B10560.12;30557 B10560.13;36842 B10560.14;36903 B10560.15;37966 B10560.16;32099 B10560.17;32295 B10560.18;32687 B10560.19;33260 B10560.20;38162 B10560.100;38202 B10560.22;38735 B10560.110;38776 B10560.24;38347 B10560.25;38869 B10560.111;38948 B10560.112;39113 B10560.28;39257 B10560.29;39426 B10560.30;39595 B10560.31;39791 B10560.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08838 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (80227) 33554432, degreeTerms% "08838 1;08843 -1;18172 -1;19590 -1;20079 -1;20982 -1;24801 -1;26818 -1;28211 -1;30809 -1;26582 -1;27043 -1;30928 -1;31080 -1;34863 -1;36842 -1;37906 -1;37966 -1;27654 -1;32295 -1;29784 -1;33260 -1;35003 -1;38202 -1;37160 -1;38776 -1;38826 -1;38869 -1;39022 -1;39113 -1;39335 -1;39426 -1;39686 -1;39791 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08843 B10560.0;18172 B10560.33;19590 B10560.2;20079 B10560.34;20982 B10560.4;24801 B10560.35;26818 B10560.6;28211 B10560.36;30809 B10560.8;26582 B10560.37;27043 B10560.123;30928 B10560.38;31080 B10560.12;34863 B10560.39;36842 B10560.14;37906 B10560.40;37966 B10560.16;27654 B10560.41;32295 B10560.18;29784 B10560.42;33260 B10560.20;35003 B10560.43;38202 B10560.22;37160 B10560.44;38776 B10560.24;38826 B10560.113;38869 B10560.111;39022 B10560.46;39113 B10560.28;39335 B10560.47;39426 B10560.30;39686 B10560.48;39791 B10560.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08838 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-111193) 16777216, degreeTerms% "08838 1;08842 -1;18554 -1;19657 -1;20079 -1;20982 -1;26455 -1;26899 -1;28211 -1;30809 -1;26772 -1;27115 -1;30928 -1;31080 -1;36810 -1;36903 -1;37906 -1;37966 -1;28518 -1;32687 -1;29784 -1;33260 -1;37071 -1;38735 -1;37160 -1;38776 -1;38905 -1;38948 -1;39022 -1;39113 -1;39504 -1;39595 -1;39686 -1;39791 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08842 B10560.0;18554 B10560.49;19657 B10560.3;20079 B10560.34;20982 B10560.4;26455 B10560.101;26899 B10560.7;28211 B10560.36;30809 B10560.8;26772 B10560.51;27115 B10560.11;30928 B10560.38;31080 B10560.12;36810 B10560.102;36903 B10560.15;37906 B10560.40;37966 B10560.16;28518 B10560.53;32687 B10560.19;29784 B10560.42;33260 B10560.20;37071 B10560.103;38735 B10560.110;37160 B10560.44;38776 B10560.24;38905 B10560.114;38948 B10560.112;39022 B10560.46;39113 B10560.28;39504 B10560.56;39595 B10560.31;39686 B10560.48;39791 B10560.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08838 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-43443) 16777216, degreeTerms% "08838 1;08841 -1;21867 -1;22788 -1;24801 -1;26818 -1;26455 -1;26899 -1;28211 -1;30809 -1;28145 -1;30557 -1;34863 -1;36842 -1;36810 -1;36903 -1;37906 -1;37966 -1;32210 -1;38162 -1;35003 -1;38202 -1;37071 -1;38735 -1;37160 -1;38776 -1;39179 -1;39257 -1;39335 -1;39426 -1;39504 -1;39595 -1;39686 -1;39791 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08841 B10560.0;21867 B10560.57;22788 B10560.5;24801 B10560.35;26818 B10560.6;26455 B10560.101;26899 B10560.7;28211 B10560.36;30809 B10560.8;28145 B10560.58;30557 B10560.13;34863 B10560.39;36842 B10560.14;36810 B10560.102;36903 B10560.15;37906 B10560.40;37966 B10560.16;32210 B10560.59;38162 B10560.100;35003 B10560.43;38202 B10560.22;37071 B10560.103;38735 B10560.110;37160 B10560.44;38776 B10560.24;39179 B10560.60;39257 B10560.29;39335 B10560.47;39426 B10560.30;39504 B10560.56;39595 B10560.31;39686 B10560.48;39791 B10560.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08838 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-284107) 67108864, degreeTerms% "08838 1;08840 -1;22543 -1;23007 -1;26582 -1;27043 -1;26772 -1;27115 -1;30928 -1;31080 -1;28145 -1;30557 -1;34863 -1;36842 -1;36810 -1;36903 -1;37906 -1;37966 -1;38283 -1;38347 -1;38826 -1;38869 -1;38905 -1;38948 -1;39022 -1;39113 -1;39179 -1;39257 -1;39335 -1;39426 -1;39504 -1;39595 -1;39686 -1;39791 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08840 B10560.0;22543 B10560.65;23007 B10560.9;26582 B10560.37;27043 B10560.123;26772 B10560.51;27115 B10560.11;30928 B10560.38;31080 B10560.12;28145 B10560.58;30557 B10560.13;34863 B10560.39;36842 B10560.14;36810 B10560.102;36903 B10560.15;37906 B10560.40;37966 B10560.16;38283 B10560.66;38347 B10560.25;38826 B10560.113;38869 B10560.111;38905 B10560.114;38948 B10560.112;39022 B10560.46;39113 B10560.28;39179 B10560.60;39257 B10560.29;39335 B10560.47;39426 B10560.30;39504 B10560.56;39595 B10560.31;39686 B10560.48;39791 B10560.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08838 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1020749) 33554432, degreeTerms% "08838 1;08839 -1;26521 -1;32099 -1;27654 -1;32295 -1;28518 -1;32687 -1;29784 -1;33260 -1;32210 -1;38162 -1;35003 -1;38202 -1;37071 -1;38735 -1;37160 -1;38776 -1;38283 -1;38347 -1;38826 -1;38869 -1;38905 -1;38948 -1;39022 -1;39113 -1;39179 -1;39257 -1;39335 -1;39426 -1;39504 -1;39595 -1;39686 -1;39791 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08839 B10560.0;26521 B10560.63;32099 B10560.17;27654 B10560.41;32295 B10560.18;28518 B10560.53;32687 B10560.19;29784 B10560.42;33260 B10560.20;32210 B10560.59;38162 B10560.100;35003 B10560.43;38202 B10560.22;37071 B10560.103;38735 B10560.110;37160 B10560.44;38776 B10560.24;38283 B10560.66;38347 B10560.25;38826 B10560.113;38869 B10560.111;38905 B10560.114;38948 B10560.112;39022 B10560.46;39113 B10560.28;39179 B10560.60;39257 B10560.29;39335 B10560.47;39426 B10560.30;39504 B10560.56;39595 B10560.31;39686 B10560.48;39791 B10560.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02820 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1157359) 67108864, degreeTerms% "02820 1;02821 -1;08851 -1;10122 -1;10667 -1;11357 -1;12660 -1;13204 -1;13677 -1;14124 -1;13503 -1;14607 -1;14790 -1;14969 -1;14689 -1;14893 -1;15139 -1;15301 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02821 B10560.67;08851 B10560.98;10122 B10560.117;12660 B10560.94;13204 B10560.104;10667 B10560.97;11357 B10560.90;13677 B10560.95;14124 B10560.91;13503 B10560.76;14607 B10560.122;14689 B10560.78;14893 B10560.79;14790 B10560.80;14969 B10560.81;15139 B10560.82;15301 B10560.83"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02820 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-373187) 16777216, degreeTerms% "02820 1;02835 -1;05700 -1;10122 -1;07926 -1;11357 -1;07880 -1;13204 -1;10746 -1;14124 -1;10059 -1;14607 -1;13152 -1;14969 -1;11263 -1;14893 -1;14065 -1;15301 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02835 B10560.67;05700 B10560.84;07880 B10560.106;07926 B10560.107;10746 B10560.87;10059 B10560.69;11263 B10560.71;13152 B10560.108;14065 B10560.75;10122 B10560.117;13204 B10560.104;11357 B10560.90;14124 B10560.91;14607 B10560.122;14893 B10560.79;14969 B10560.81;15301 B10560.83"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10624
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10640

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02820 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-534797) 67108864, degreeTerms% "02820 1;02826 -1;06602 -1;10667 -1;07926 -1;11357 -1;10227 -1;13677 -1;10746 -1;14124 -1;12601 -1;14790 -1;13152 -1;14969 -1;13636 -1;15139 -1;14065 -1;15301 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02826 B10560.67;06602 B10560.96;07926 B10560.107;10227 B10560.93;10746 B10560.87;12601 B10560.72;13152 B10560.108;13636 B10560.74;14065 B10560.75;10667 B10560.97;11357 B10560.90;13677 B10560.95;14124 B10560.91;14790 B10560.80;14969 B10560.81;15139 B10560.82;15301 B10560.83"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02820 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-567969) 33554432, degreeTerms% "02820 1;02830 -1;06440 -1;12660 -1;07880 -1;13204 -1;10227 -1;13677 -1;10746 -1;14124 -1;10440 -1;14689 -1;11263 -1;14893 -1;13636 -1;15139 -1;14065 -1;15301 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02830 B10560.67;06440 B10560.92;07880 B10560.106;10227 B10560.93;10746 B10560.87;10440 B10560.70;11263 B10560.71;13636 B10560.74;14065 B10560.75;12660 B10560.94;13204 B10560.104;13677 B10560.95;14124 B10560.91;14689 B10560.78;14893 B10560.79;15139 B10560.82;15301 B10560.83"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02820 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-251827) 67108864, degreeTerms% "02820 1;02823 -1;08679 -1;13503 -1;10059 -1;14607 -1;12601 -1;14790 -1;13152 -1;14969 -1;10440 -1;14689 -1;11263 -1;14893 -1;13636 -1;15139 -1;14065 -1;15301 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02823 B10560.67;08679 B10560.68;10059 B10560.69;10440 B10560.70;11263 B10560.71;12601 B10560.72;13152 B10560.108;13636 B10560.74;14065 B10560.75;13503 B10560.76;14607 B10560.122;14689 B10560.78;14893 B10560.79;14790 B10560.80;14969 B10560.81;15139 B10560.82;15301 B10560.83"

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08845 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1732177) 67108864, degreeTerms% "08845 1;08851 -1;17814 -1;19591 -1;19658 -1;20984 -1;22792 -1;26820 -1;26900 -1;30811 -1;22993 -1;27038 -1;27113 -1;31075 -1;30560 -1;36843 -1;36904 -1;37967 -1;32100 -1;32296 -1;32688 -1;33261 -1;38163 -1;38203 -1;38736 -1;38777 -1;38344 -1;38870 -1;38949 -1;39114 -1;39258 -1;39427 -1;39596 -1;39792 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08851 B10560.0;17814 B10560.1;19591 B10560.2;19658 B10560.3;20984 B10560.4;22792 B10560.5;26820 B10560.6;26900 B10560.7;30811 B10560.8;22993 B10560.9;27038 B10560.123;27113 B10560.11;31075 B10560.12;30560 B10560.13;36843 B10560.14;36904 B10560.15;37967 B10560.16;32100 B10560.17;32296 B10560.18;32688 B10560.19;33261 B10560.20;38163 B10560.100;38203 B10560.22;38736 B10560.110;38777 B10560.24;38344 B10560.25;38870 B10560.26;38949 B10560.112;39114 B10560.28;39258 B10560.29;39427 B10560.30;39596 B10560.31;39792 B10560.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08845 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-665071) 33554432, degreeTerms% "08845 1;08850 -1;18173 -1;19591 -1;20080 -1;20984 -1;24804 -1;26820 -1;28213 -1;30811 -1;26571 -1;27038 -1;30923 -1;31075 -1;34864 -1;36843 -1;37907 -1;37967 -1;27656 -1;32296 -1;29785 -1;33261 -1;35005 -1;38203 -1;37161 -1;38777 -1;38827 -1;38870 -1;39023 -1;39114 -1;39336 -1;39427 -1;39687 -1;39792 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08850 B10560.0;18173 B10560.33;19591 B10560.2;20080 B10560.34;20984 B10560.4;24804 B10560.35;26820 B10560.6;28213 B10560.36;30811 B10560.8;26571 B10560.37;27038 B10560.123;30923 B10560.38;31075 B10560.12;34864 B10560.39;36843 B10560.14;37907 B10560.40;37967 B10560.16;27656 B10560.41;32296 B10560.18;29785 B10560.42;33261 B10560.20;35005 B10560.43;38203 B10560.22;37161 B10560.44;38777 B10560.24;38827 B10560.45;38870 B10560.26;39023 B10560.46;39114 B10560.28;39336 B10560.47;39427 B10560.30;39687 B10560.48;39792 B10560.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08845 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1248329) 67108864, degreeTerms% "08845 1;08849 -1;18555 -1;19658 -1;20080 -1;20984 -1;26456 -1;26900 -1;28213 -1;30811 -1;26769 -1;27113 -1;30923 -1;31075 -1;36811 -1;36904 -1;37907 -1;37967 -1;28519 -1;32688 -1;29785 -1;33261 -1;37072 -1;38736 -1;37161 -1;38777 -1;38906 -1;38949 -1;39023 -1;39114 -1;39505 -1;39596 -1;39687 -1;39792 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08849 B10560.0;18555 B10560.49;19658 B10560.3;20080 B10560.34;20984 B10560.4;26456 B10560.101;26900 B10560.7;28213 B10560.36;30811 B10560.8;26769 B10560.51;27113 B10560.11;30923 B10560.38;31075 B10560.12;36811 B10560.102;36904 B10560.15;37907 B10560.40;37967 B10560.16;28519 B10560.53;32688 B10560.19;29785 B10560.42;33261 B10560.20;37072 B10560.103;38736 B10560.110;37161 B10560.44;38777 B10560.24;38906 B10560.114;38949 B10560.112;39023 B10560.46;39114 B10560.28;39505 B10560.56;39596 B10560.31;39687 B10560.48;39792 B10560.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08845 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1499823) 67108864, degreeTerms% "08845 1;08848 -1;21873 -1;22792 -1;24804 -1;26820 -1;26456 -1;26900 -1;28213 -1;30811 -1;28148 -1;30560 -1;34864 -1;36843 -1;36811 -1;36904 -1;37907 -1;37967 -1;32217 -1;38163 -1;35005 -1;38203 -1;37072 -1;38736 -1;37161 -1;38777 -1;39180 -1;39258 -1;39336 -1;39427 -1;39505 -1;39596 -1;39687 -1;39792 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08848 B10560.0;21873 B10560.57;22792 B10560.5;24804 B10560.35;26820 B10560.6;26456 B10560.101;26900 B10560.7;28213 B10560.36;30811 B10560.8;28148 B10560.58;30560 B10560.13;34864 B10560.39;36843 B10560.14;36811 B10560.102;36904 B10560.15;37907 B10560.40;37967 B10560.16;32217 B10560.59;38163 B10560.100;35005 B10560.43;38203 B10560.22;37072 B10560.103;38736 B10560.110;37161 B10560.44;38777 B10560.24;39180 B10560.60;39258 B10560.29;39336 B10560.47;39427 B10560.30;39505 B10560.56;39596 B10560.31;39687 B10560.48;39792 B10560.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08845 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1917571) 67108864, degreeTerms% "08845 1;08847 -1;22528 -1;22993 -1;26571 -1;27038 -1;26769 -1;27113 -1;30923 -1;31075 -1;28148 -1;30560 -1;34864 -1;36843 -1;36811 -1;36904 -1;37907 -1;37967 -1;38261 -1;38344 -1;38827 -1;38870 -1;38906 -1;38949 -1;39023 -1;39114 -1;39180 -1;39258 -1;39336 -1;39427 -1;39505 -1;39596 -1;39687 -1;39792 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08847 B10560.0;22528 B10560.65;22993 B10560.9;26571 B10560.37;27038 B10560.123;26769 B10560.51;27113 B10560.11;30923 B10560.38;31075 B10560.12;28148 B10560.58;30560 B10560.13;34864 B10560.39;36843 B10560.14;36811 B10560.102;36904 B10560.15;37907 B10560.40;37967 B10560.16;38261 B10560.66;38344 B10560.25;38827 B10560.45;38870 B10560.26;38906 B10560.114;38949 B10560.112;39023 B10560.46;39114 B10560.28;39180 B10560.60;39258 B10560.29;39336 B10560.47;39427 B10560.30;39505 B10560.56;39596 B10560.31;39687 B10560.48;39792 B10560.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08845 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3343663) 67108864, degreeTerms% "08845 1;08846 -1;26523 -1;32100 -1;27656 -1;32296 -1;28519 -1;32688 -1;29785 -1;33261 -1;32217 -1;38163 -1;35005 -1;38203 -1;37072 -1;38736 -1;37161 -1;38777 -1;38261 -1;38344 -1;38827 -1;38870 -1;38906 -1;38949 -1;39023 -1;39114 -1;39180 -1;39258 -1;39336 -1;39427 -1;39505 -1;39596 -1;39687 -1;39792 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08846 B10560.0;26523 B10560.63;32100 B10560.17;27656 B10560.41;32296 B10560.18;28519 B10560.53;32688 B10560.19;29785 B10560.42;33261 B10560.20;32217 B10560.59;38163 B10560.100;35005 B10560.43;38203 B10560.22;37072 B10560.103;38736 B10560.110;37161 B10560.44;38777 B10560.24;38261 B10560.66;38344 B10560.25;38827 B10560.45;38870 B10560.26;38906 B10560.114;38949 B10560.112;39023 B10560.46;39114 B10560.28;39180 B10560.60;39258 B10560.29;39336 B10560.47;39427 B10560.30;39505 B10560.56;39596 B10560.31;39687 B10560.48;39792 B10560.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02862 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-299503) 33554432, degreeTerms% "02862 1;02863 -1;08858 -1;10128 -1;10506 -1;11364 -1;12655 -1;13210 -1;13684 -1;14131 -1;13616 -1;14616 -1;14797 -1;14997 -1;14704 -1;14921 -1;15177 -1;15339 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02863 B10560.67;08858 B10560.98;10128 B10560.88;12655 B10560.121;13210 B10560.104;10506 B10560.97;11364 B10560.90;13684 B10560.95;14131 B10560.91;13616 B10560.76;14616 B10560.77;14704 B10560.119;14921 B10560.79;14797 B10560.80;14997 B10560.81;15177 B10560.82;15339 B10560.83"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02862 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1126591) 67108864, degreeTerms% "02862 1;02877 -1;05721 -1;10128 -1;07932 -1;11364 -1;07893 -1;13210 -1;10760 -1;14131 -1;10085 -1;14616 -1;13165 -1;14997 -1;11282 -1;14921 -1;14077 -1;15339 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02877 B10560.67;05721 B10560.84;07893 B10560.106;07932 B10560.107;10760 B10560.87;10085 B10560.69;11282 B10560.71;13165 B10560.108;14077 B10560.75;10128 B10560.88;13210 B10560.104;11364 B10560.90;14131 B10560.91;14616 B10560.77;14921 B10560.79;14997 B10560.81;15339 B10560.83"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02862 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-96941) 16777216, degreeTerms% "02862 1;02868 -1;06483 -1;10506 -1;07932 -1;11364 -1;10222 -1;13684 -1;10760 -1;14131 -1;12615 -1;14797 -1;13165 -1;14997 -1;13629 -1;15177 -1;14077 -1;15339 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02868 B10560.67;06483 B10560.96;07932 B10560.107;10222 B10560.120;10760 B10560.87;12615 B10560.72;13165 B10560.108;13629 B10560.118;14077 B10560.75;10506 B10560.97;11364 B10560.90;13684 B10560.95;14131 B10560.91;14797 B10560.80;14997 B10560.81;15177 B10560.82;15339 B10560.83"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02862 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (163747) 33554432, degreeTerms% "02862 1;02872 -1;06412 -1;12655 -1;07893 -1;13210 -1;10222 -1;13684 -1;10760 -1;14131 -1;10419 -1;14704 -1;11282 -1;14921 -1;13629 -1;15177 -1;14077 -1;15339 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02872 B10560.67;06412 B10560.92;07893 B10560.106;10222 B10560.120;10760 B10560.87;10419 B10560.70;11282 B10560.71;13629 B10560.118;14077 B10560.75;12655 B10560.121;13210 B10560.104;13684 B10560.95;14131 B10560.91;14704 B10560.119;14921 B10560.79;15177 B10560.82;15339 B10560.83"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02862 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (261239) 67108864, degreeTerms% "02862 1;02865 -1;08826 -1;13616 -1;10085 -1;14616 -1;12615 -1;14797 -1;13165 -1;14997 -1;10419 -1;14704 -1;11282 -1;14921 -1;13629 -1;15177 -1;14077 -1;15339 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02865 B10560.67;08826 B10560.68;10085 B10560.69;10419 B10560.70;11282 B10560.71;12615 B10560.72;13165 B10560.108;13629 B10560.118;14077 B10560.75;13616 B10560.76;14616 B10560.77;14704 B10560.119;14921 B10560.79;14797 B10560.80;14997 B10560.81;15177 B10560.82;15339 B10560.83"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08852 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-424457) 33554432, degreeTerms% "08852 1;08858 -1;17815 -1;19593 -1;19648 -1;20985 -1;22789 -1;26821 -1;26887 -1;30812 -1;23008 -1;27047 -1;27110 -1;31083 -1;30558 -1;36847 -1;36898 -1;37970 -1;32101 -1;32297 -1;32666 -1;33263 -1;38164 -1;38204 -1;38737 -1;38778 -1;38349 -1;38871 -1;38950 -1;39115 -1;39259 -1;39428 -1;39597 -1;39793 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08858 B10560.0;17815 B10560.1;19593 B10560.2;19648 B10560.3;20985 B10560.4;22789 B10560.5;26821 B10560.6;26887 B10560.7;30812 B10560.8;23008 B10560.9;27047 B10560.123;27110 B10560.11;31083 B10560.12;30558 B10560.13;36847 B10560.14;36898 B10560.15;37970 B10560.16;32101 B10560.17;32297 B10560.18;32666 B10560.19;33263 B10560.20;38164 B10560.100;38204 B10560.22;38737 B10560.23;38778 B10560.24;38349 B10560.25;38871 B10560.111;38950 B10560.112;39115 B10560.28;39259 B10560.29;39428 B10560.30;39597 B10560.31;39793 B10560.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08852 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1599525) 67108864, degreeTerms% "08852 1;08857 -1;18177 -1;19593 -1;20081 -1;20985 -1;24807 -1;26821 -1;28214 -1;30812 -1;26586 -1;27047 -1;30930 -1;31083 -1;34868 -1;36847 -1;37909 -1;37970 -1;27657 -1;32297 -1;29787 -1;33263 -1;35007 -1;38204 -1;37163 -1;38778 -1;38828 -1;38871 -1;39024 -1;39115 -1;39337 -1;39428 -1;39688 -1;39793 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08857 B10560.0;18177 B10560.33;19593 B10560.2;20081 B10560.34;20985 B10560.4;24807 B10560.35;26821 B10560.6;28214 B10560.36;30812 B10560.8;26586 B10560.37;27047 B10560.123;30930 B10560.38;31083 B10560.12;34868 B10560.39;36847 B10560.14;37909 B10560.40;37970 B10560.16;27657 B10560.41;32297 B10560.18;29787 B10560.42;33263 B10560.20;35007 B10560.43;38204 B10560.22;37163 B10560.44;38778 B10560.24;38828 B10560.113;38871 B10560.111;39024 B10560.46;39115 B10560.28;39337 B10560.47;39428 B10560.30;39688 B10560.48;39793 B10560.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10640
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10656

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08852 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-120725) 8388608, degreeTerms% "08852 1;08856 -1;18527 -1;19648 -1;20081 -1;20985 -1;26447 -1;26887 -1;28214 -1;30812 -1;26762 -1;27110 -1;30930 -1;31083 -1;36800 -1;36898 -1;37909 -1;37970 -1;28492 -1;32666 -1;29787 -1;33263 -1;37073 -1;38737 -1;37163 -1;38778 -1;38907 -1;38950 -1;39024 -1;39115 -1;39506 -1;39597 -1;39688 -1;39793 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08856 B10560.0;18527 B10560.49;19648 B10560.3;20081 B10560.34;20985 B10560.4;26447 B10560.50;26887 B10560.7;28214 B10560.36;30812 B10560.8;26762 B10560.51;27110 B10560.11;30930 B10560.38;31083 B10560.12;36800 B10560.52;36898 B10560.15;37909 B10560.40;37970 B10560.16;28492 B10560.53;32666 B10560.19;29787 B10560.42;33263 B10560.20;37073 B10560.103;38737 B10560.23;37163 B10560.44;38778 B10560.24;38907 B10560.114;38950 B10560.112;39024 B10560.46;39115 B10560.28;39506 B10560.56;39597 B10560.31;39688 B10560.48;39793 B10560.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08852 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-787231) 33554432, degreeTerms% "08852 1;08855 -1;21868 -1;22789 -1;24807 -1;26821 -1;26447 -1;26887 -1;28214 -1;30812 -1;28146 -1;30558 -1;34868 -1;36847 -1;36800 -1;36898 -1;37909 -1;37970 -1;32211 -1;38164 -1;35007 -1;38204 -1;37073 -1;38737 -1;37163 -1;38778 -1;39181 -1;39259 -1;39337 -1;39428 -1;39506 -1;39597 -1;39688 -1;39793 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08855 B10560.0;21868 B10560.57;22789 B10560.5;24807 B10560.35;26821 B10560.6;26447 B10560.50;26887 B10560.7;28214 B10560.36;30812 B10560.8;28146 B10560.58;30558 B10560.13;34868 B10560.39;36847 B10560.14;36800 B10560.52;36898 B10560.15;37909 B10560.40;37970 B10560.16;32211 B10560.59;38164 B10560.100;35007 B10560.43;38204 B10560.22;37073 B10560.103;38737 B10560.23;37163 B10560.44;38778 B10560.24;39181 B10560.60;39259 B10560.29;39337 B10560.47;39428 B10560.30;39506 B10560.56;39597 B10560.31;39688 B10560.48;39793 B10560.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08852 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1520047) 67108864, degreeTerms% "08852 1;08854 -1;22545 -1;23008 -1;26586 -1;27047 -1;26762 -1;27110 -1;30930 -1;31083 -1;28146 -1;30558 -1;34868 -1;36847 -1;36800 -1;36898 -1;37909 -1;37970 -1;38285 -1;38349 -1;38828 -1;38871 -1;38907 -1;38950 -1;39024 -1;39115 -1;39181 -1;39259 -1;39337 -1;39428 -1;39506 -1;39597 -1;39688 -1;39793 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08854 B10560.0;22545 B10560.65;23008 B10560.9;26586 B10560.37;27047 B10560.123;26762 B10560.51;27110 B10560.11;30930 B10560.38;31083 B10560.12;28146 B10560.58;30558 B10560.13;34868 B10560.39;36847 B10560.14;36800 B10560.52;36898 B10560.15;37909 B10560.40;37970 B10560.16;38285 B10560.66;38349 B10560.25;38828 B10560.113;38871 B10560.111;38907 B10560.114;38950 B10560.112;39024 B10560.46;39115 B10560.28;39181 B10560.60;39259 B10560.29;39337 B10560.47;39428 B10560.30;39506 B10560.56;39597 B10560.31;39688 B10560.48;39793 B10560.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08852 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1399911) 33554432, degreeTerms% "08852 1;08853 -1;26524 -1;32101 -1;27657 -1;32297 -1;28492 -1;32666 -1;29787 -1;33263 -1;32211 -1;38164 -1;35007 -1;38204 -1;37073 -1;38737 -1;37163 -1;38778 -1;38285 -1;38349 -1;38828 -1;38871 -1;38907 -1;38950 -1;39024 -1;39115 -1;39181 -1;39259 -1;39337 -1;39428 -1;39506 -1;39597 -1;39688 -1;39793 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08853 B10560.0;26524 B10560.63;32101 B10560.17;27657 B10560.41;32297 B10560.18;28492 B10560.53;32666 B10560.19;29787 B10560.42;33263 B10560.20;32211 B10560.59;38164 B10560.100;35007 B10560.43;38204 B10560.22;37073 B10560.103;38737 B10560.23;37163 B10560.44;38778 B10560.24;38285 B10560.66;38349 B10560.25;38828 B10560.113;38871 B10560.111;38907 B10560.114;38950 B10560.112;39024 B10560.46;39115 B10560.28;39181 B10560.60;39259 B10560.29;39337 B10560.47;39428 B10560.30;39506 B10560.56;39597 B10560.31;39688 B10560.48;39793 B10560.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02904 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1363731) 33554432, degreeTerms% "02904 1;02905 -1;08865 -1;10135 -1;10597 -1;11378 -1;12667 -1;13216 -1;13696 -1;14145 -1;13550 -1;14629 -1;14803 -1;15004 -1;14715 -1;14949 -1;15191 -1;15353 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02905 B10560.67;08865 B10560.98;10135 B10560.88;12667 B10560.94;13216 B10560.104;10597 B10560.97;11378 B10560.90;13696 B10560.95;14145 B10560.91;13550 B10560.76;14629 B10560.122;14715 B10560.119;14949 B10560.79;14803 B10560.80;15004 B10560.81;15191 B10560.82;15353 B10560.83"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02904 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-678929) 33554432, degreeTerms% "02904 1;02919 -1;05735 -1;10135 -1;07939 -1;11378 -1;07906 -1;13216 -1;10788 -1;14145 -1;10099 -1;14629 -1;13177 -1;15004 -1;11295 -1;14949 -1;14096 -1;15353 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02919 B10560.67;05735 B10560.84;07906 B10560.106;07939 B10560.107;10788 B10560.87;10099 B10560.69;11295 B10560.71;13177 B10560.108;14096 B10560.75;10135 B10560.88;13216 B10560.104;11378 B10560.90;14145 B10560.91;14629 B10560.122;14949 B10560.79;15004 B10560.81;15353 B10560.83"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02904 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1185817) 67108864, degreeTerms% "02904 1;02910 -1;06525 -1;10597 -1;07939 -1;11378 -1;10241 -1;13696 -1;10788 -1;14145 -1;12629 -1;14803 -1;13177 -1;15004 -1;13650 -1;15191 -1;14096 -1;15353 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02910 B10560.67;06525 B10560.96;07939 B10560.107;10241 B10560.120;10788 B10560.87;12629 B10560.72;13177 B10560.108;13650 B10560.118;14096 B10560.75;10597 B10560.97;11378 B10560.90;13696 B10560.95;14145 B10560.91;14803 B10560.80;15004 B10560.81;15191 B10560.82;15353 B10560.83"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02904 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-74791) 16777216, degreeTerms% "02904 1;02914 -1;06454 -1;12667 -1;07906 -1;13216 -1;10241 -1;13696 -1;10788 -1;14145 -1;10461 -1;14715 -1;11295 -1;14949 -1;13650 -1;15191 -1;14096 -1;15353 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02914 B10560.67;06454 B10560.92;07906 B10560.106;10241 B10560.120;10788 B10560.87;10461 B10560.70;11295 B10560.71;13650 B10560.118;14096 B10560.75;12667 B10560.94;13216 B10560.104;13696 B10560.95;14145 B10560.91;14715 B10560.119;14949 B10560.79;15191 B10560.82;15353 B10560.83"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02904 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2900263) 67108864, degreeTerms% "02904 1;02907 -1;08728 -1;13550 -1;10099 -1;14629 -1;12629 -1;14803 -1;13177 -1;15004 -1;10461 -1;14715 -1;11295 -1;14949 -1;13650 -1;15191 -1;14096 -1;15353 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02907 B10560.67;08728 B10560.68;10099 B10560.69;10461 B10560.70;11295 B10560.71;12629 B10560.72;13177 B10560.108;13650 B10560.118;14096 B10560.75;13550 B10560.76;14629 B10560.122;14715 B10560.119;14949 B10560.79;14803 B10560.80;15004 B10560.81;15191 B10560.82;15353 B10560.83"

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08859 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-470991) 33554432, degreeTerms% "08859 1;08865 -1;17816 -1;19594 -1;19652 -1;20987 -1;22793 -1;26822 -1;26896 -1;30814 -1;22998 -1;27045 -1;27101 -1;31082 -1;30561 -1;36849 -1;36901 -1;37971 -1;32102 -1;32298 -1;32674 -1;33264 -1;38165 -1;38205 -1;38738 -1;38779 -1;38348 -1;38872 -1;38951 -1;39116 -1;39260 -1;39429 -1;39598 -1;39794 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08865 B10560.0;17816 B10560.1;19594 B10560.2;19652 B10560.3;20987 B10560.4;22793 B10560.5;26822 B10560.6;26896 B10560.7;30814 B10560.8;22998 B10560.9;27045 B10560.123;27101 B10560.11;31082 B10560.12;30561 B10560.13;36849 B10560.14;36901 B10560.15;37971 B10560.16;32102 B10560.17;32298 B10560.18;32674 B10560.19;33264 B10560.20;38165 B10560.100;38205 B10560.22;38738 B10560.110;38779 B10560.24;38348 B10560.25;38872 B10560.111;38951 B10560.27;39116 B10560.28;39260 B10560.29;39429 B10560.30;39598 B10560.31;39794 B10560.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08859 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1145023) 67108864, degreeTerms% "08859 1;08864 -1;18178 -1;19594 -1;20082 -1;20987 -1;24810 -1;26822 -1;28216 -1;30814 -1;26584 -1;27045 -1;30929 -1;31082 -1;34869 -1;36849 -1;37910 -1;37971 -1;27658 -1;32298 -1;29788 -1;33264 -1;35010 -1;38205 -1;37164 -1;38779 -1;38829 -1;38872 -1;39025 -1;39116 -1;39338 -1;39429 -1;39689 -1;39794 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08864 B10560.0;18178 B10560.33;19594 B10560.2;20082 B10560.34;20987 B10560.4;24810 B10560.35;26822 B10560.6;28216 B10560.36;30814 B10560.8;26584 B10560.37;27045 B10560.123;30929 B10560.38;31082 B10560.12;34869 B10560.39;36849 B10560.14;37910 B10560.40;37971 B10560.16;27658 B10560.41;32298 B10560.18;29788 B10560.42;33264 B10560.20;35010 B10560.43;38205 B10560.22;37164 B10560.44;38779 B10560.24;38829 B10560.113;38872 B10560.111;39025 B10560.46;39116 B10560.28;39338 B10560.47;39429 B10560.30;39689 B10560.48;39794 B10560.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08859 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2486201) 67108864, degreeTerms% "08859 1;08863 -1;18534 -1;19652 -1;20082 -1;20987 -1;26452 -1;26896 -1;28216 -1;30814 -1;26751 -1;27101 -1;30929 -1;31082 -1;36806 -1;36901 -1;37910 -1;37971 -1;28507 -1;32674 -1;29788 -1;33264 -1;37074 -1;38738 -1;37164 -1;38779 -1;38908 -1;38951 -1;39025 -1;39116 -1;39507 -1;39598 -1;39689 -1;39794 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08863 B10560.0;18534 B10560.49;19652 B10560.3;20082 B10560.34;20987 B10560.4;26452 B10560.50;26896 B10560.7;28216 B10560.36;30814 B10560.8;26751 B10560.51;27101 B10560.11;30929 B10560.38;31082 B10560.12;36806 B10560.52;36901 B10560.15;37910 B10560.40;37971 B10560.16;28507 B10560.53;32674 B10560.19;29788 B10560.42;33264 B10560.20;37074 B10560.103;38738 B10560.110;37164 B10560.44;38779 B10560.24;38908 B10560.55;38951 B10560.27;39025 B10560.46;39116 B10560.28;39507 B10560.56;39598 B10560.31;39689 B10560.48;39794 B10560.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08859 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-421195) 33554432, degreeTerms% "08859 1;08862 -1;21874 -1;22793 -1;24810 -1;26822 -1;26452 -1;26896 -1;28216 -1;30814 -1;28149 -1;30561 -1;34869 -1;36849 -1;36806 -1;36901 -1;37910 -1;37971 -1;32219 -1;38165 -1;35010 -1;38205 -1;37074 -1;38738 -1;37164 -1;38779 -1;39182 -1;39260 -1;39338 -1;39429 -1;39507 -1;39598 -1;39689 -1;39794 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08862 B10560.0;21874 B10560.57;22793 B10560.5;24810 B10560.35;26822 B10560.6;26452 B10560.50;26896 B10560.7;28216 B10560.36;30814 B10560.8;28149 B10560.58;30561 B10560.13;34869 B10560.39;36849 B10560.14;36806 B10560.52;36901 B10560.15;37910 B10560.40;37971 B10560.16;32219 B10560.59;38165 B10560.100;35010 B10560.43;38205 B10560.22;37074 B10560.103;38738 B10560.110;37164 B10560.44;38779 B10560.24;39182 B10560.60;39260 B10560.29;39338 B10560.47;39429 B10560.30;39507 B10560.56;39598 B10560.31;39689 B10560.48;39794 B10560.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08859 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-677353) 33554432, degreeTerms% "08859 1;08861 -1;22535 -1;22998 -1;26584 -1;27045 -1;26751 -1;27101 -1;30929 -1;31082 -1;28149 -1;30561 -1;34869 -1;36849 -1;36806 -1;36901 -1;37910 -1;37971 -1;38270 -1;38348 -1;38829 -1;38872 -1;38908 -1;38951 -1;39025 -1;39116 -1;39182 -1;39260 -1;39338 -1;39429 -1;39507 -1;39598 -1;39689 -1;39794 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08861 B10560.0;22535 B10560.65;22998 B10560.9;26584 B10560.37;27045 B10560.123;26751 B10560.51;27101 B10560.11;30929 B10560.38;31082 B10560.12;28149 B10560.58;30561 B10560.13;34869 B10560.39;36849 B10560.14;36806 B10560.52;36901 B10560.15;37910 B10560.40;37971 B10560.16;38270 B10560.66;38348 B10560.25;38829 B10560.113;38872 B10560.111;38908 B10560.55;38951 B10560.27;39025 B10560.46;39116 B10560.28;39182 B10560.60;39260 B10560.29;39338 B10560.47;39429 B10560.30;39507 B10560.56;39598 B10560.31;39689 B10560.48;39794 B10560.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08859 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1783221) 33554432, degreeTerms% "08859 1;08860 -1;26525 -1;32102 -1;27658 -1;32298 -1;28507 -1;32674 -1;29788 -1;33264 -1;32219 -1;38165 -1;35010 -1;38205 -1;37074 -1;38738 -1;37164 -1;38779 -1;38270 -1;38348 -1;38829 -1;38872 -1;38908 -1;38951 -1;39025 -1;39116 -1;39182 -1;39260 -1;39338 -1;39429 -1;39507 -1;39598 -1;39689 -1;39794 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08860 B10560.0;26525 B10560.63;32102 B10560.17;27658 B10560.41;32298 B10560.18;28507 B10560.53;32674 B10560.19;29788 B10560.42;33264 B10560.20;32219 B10560.59;38165 B10560.100;35010 B10560.43;38205 B10560.22;37074 B10560.103;38738 B10560.110;37164 B10560.44;38779 B10560.24;38270 B10560.66;38348 B10560.25;38829 B10560.113;38872 B10560.111;38908 B10560.55;38951 B10560.27;39025 B10560.46;39116 B10560.28;39182 B10560.60;39260 B10560.29;39338 B10560.47;39429 B10560.30;39507 B10560.56;39598 B10560.31;39689 B10560.48;39794 B10560.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02925 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (209563) 67108864, degreeTerms% "02925 1;02926 -1;08872 -1;10143 -1;10688 -1;11398 -1;12713 -1;13290 -1;13771 -1;14211 -1;13463 -1;14602 -1;14829 -1;15018 -1;14721 -1;14956 -1;15198 -1;15360 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02926 B10560.67;08872 B10560.98;10143 B10560.117;12713 B10560.94;13290 B10560.104;10688 B10560.97;11398 B10560.90;13771 B10560.95;14211 B10560.91;13463 B10560.76;14602 B10560.124;14721 B10560.78;14956 B10560.79;14829 B10560.80;15018 B10560.81;15198 B10560.82;15360 B10560.83"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10656
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10672

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02925 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-444027) 67108864, degreeTerms% "02925 1;02940 -1;05742 -1;10143 -1;07984 -1;11398 -1;07950 -1;13290 -1;10826 -1;14211 -1;10053 -1;14602 -1;13234 -1;15018 -1;11302 -1;14956 -1;14172 -1;15360 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02940 B10560.67;05742 B10560.84;07950 B10560.106;07984 B10560.107;10826 B10560.87;10053 B10560.125;11302 B10560.71;13234 B10560.108;14172 B10560.75;10143 B10560.117;13290 B10560.104;11398 B10560.90;14211 B10560.91;14602 B10560.124;14956 B10560.79;15018 B10560.81;15360 B10560.83"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02925 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-509695) 33554432, degreeTerms% "02925 1;02931 -1;06637 -1;10688 -1;07984 -1;11398 -1;10248 -1;13771 -1;10826 -1;14211 -1;12672 -1;14829 -1;13234 -1;15018 -1;13723 -1;15198 -1;14172 -1;15360 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02931 B10560.67;06637 B10560.96;07984 B10560.107;10248 B10560.93;10826 B10560.87;12672 B10560.72;13234 B10560.108;13723 B10560.74;14172 B10560.75;10688 B10560.97;11398 B10560.90;13771 B10560.95;14211 B10560.91;14829 B10560.80;15018 B10560.81;15198 B10560.82;15360 B10560.83"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02925 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (56669) 16777216, degreeTerms% "02925 1;02935 -1;06615 -1;12713 -1;07950 -1;13290 -1;10248 -1;13771 -1;10826 -1;14211 -1;10622 -1;14721 -1;11302 -1;14956 -1;13723 -1;15198 -1;14172 -1;15360 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02935 B10560.67;06615 B10560.92;07950 B10560.106;10248 B10560.93;10826 B10560.87;10622 B10560.70;11302 B10560.71;13723 B10560.74;14172 B10560.75;12713 B10560.94;13290 B10560.104;13771 B10560.95;14211 B10560.91;14721 B10560.78;14956 B10560.79;15198 B10560.82;15360 B10560.83"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02925 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (527) 131072, degreeTerms% "02925 1;02928 -1;08658 -1;13463 -1;10053 -1;14602 -1;12672 -1;14829 -1;13234 -1;15018 -1;10622 -1;14721 -1;11302 -1;14956 -1;13723 -1;15198 -1;14172 -1;15360 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02928 B10560.67;08658 B10560.68;10053 B10560.125;10622 B10560.70;11302 B10560.71;12672 B10560.72;13234 B10560.108;13723 B10560.74;14172 B10560.75;13463 B10560.76;14602 B10560.124;14721 B10560.78;14956 B10560.79;14829 B10560.80;15018 B10560.81;15198 B10560.82;15360 B10560.83"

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08866 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-793869) 67108864, degreeTerms% "08866 1;08872 -1;17817 -1;19595 -1;19659 -1;20988 -1;22806 -1;26829 -1;26902 -1;30816 -1;22989 -1;27036 -1;27112 -1;31074 -1;30575 -1;36850 -1;36907 -1;37972 -1;32106 -1;32303 -1;32693 -1;33269 -1;38170 -1;38209 -1;38743 -1;38784 -1;38343 -1;38869 -1;38952 -1;39117 -1;39261 -1;39430 -1;39599 -1;39795 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08872 B10560.0;17817 B10560.1;19595 B10560.2;19659 B10560.3;20988 B10560.4;22806 B10560.5;26829 B10560.6;26902 B10560.7;30816 B10560.8;22989 B10560.9;27036 B10560.123;27112 B10560.11;31074 B10560.12;30575 B10560.13;36850 B10560.14;36907 B10560.15;37972 B10560.16;32106 B10560.17;32303 B10560.18;32693 B10560.19;33269 B10560.20;38170 B10560.100;38209 B10560.22;38743 B10560.110;38784 B10560.24;38343 B10560.25;38869 B10560.26;38952 B10560.112;39117 B10560.28;39261 B10560.29;39430 B10560.30;39599 B10560.31;39795 B10560.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08866 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-533513) 67108864, degreeTerms% "08866 1;08871 -1;18179 -1;19595 -1;20085 -1;20988 -1;24828 -1;26829 -1;28228 -1;30816 -1;26569 -1;27036 -1;30921 -1;31074 -1;34871 -1;36850 -1;37911 -1;37972 -1;27669 -1;32303 -1;29792 -1;33269 -1;35018 -1;38209 -1;37169 -1;38784 -1;38826 -1;38869 -1;39026 -1;39117 -1;39339 -1;39430 -1;39690 -1;39795 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08871 B10560.0;18179 B10560.33;19595 B10560.2;20085 B10560.34;20988 B10560.4;24828 B10560.35;26829 B10560.6;28228 B10560.36;30816 B10560.8;26569 B10560.37;27036 B10560.123;30921 B10560.38;31074 B10560.12;34871 B10560.39;36850 B10560.14;37911 B10560.40;37972 B10560.16;27669 B10560.41;32303 B10560.18;29792 B10560.42;33269 B10560.20;35018 B10560.43;38209 B10560.22;37169 B10560.44;38784 B10560.24;38826 B10560.45;38869 B10560.26;39026 B10560.46;39117 B10560.28;39339 B10560.47;39430 B10560.30;39690 B10560.48;39795 B10560.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08866 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-182143) 33554432, degreeTerms% "08866 1;08870 -1;18556 -1;19659 -1;20085 -1;20988 -1;26457 -1;26902 -1;28228 -1;30816 -1;26767 -1;27112 -1;30921 -1;31074 -1;36813 -1;36907 -1;37911 -1;37972 -1;28523 -1;32693 -1;29792 -1;33269 -1;37079 -1;38743 -1;37169 -1;38784 -1;38909 -1;38952 -1;39026 -1;39117 -1;39508 -1;39599 -1;39690 -1;39795 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08870 B10560.0;18556 B10560.49;19659 B10560.3;20085 B10560.34;20988 B10560.4;26457 B10560.101;26902 B10560.7;28228 B10560.36;30816 B10560.8;26767 B10560.51;27112 B10560.11;30921 B10560.38;31074 B10560.12;36813 B10560.102;36907 B10560.15;37911 B10560.40;37972 B10560.16;28523 B10560.53;32693 B10560.19;29792 B10560.42;33269 B10560.20;37079 B10560.103;38743 B10560.110;37169 B10560.44;38784 B10560.24;38909 B10560.114;38952 B10560.112;39026 B10560.46;39117 B10560.28;39508 B10560.56;39599 B10560.31;39690 B10560.48;39795 B10560.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08866 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-59231) 8388608, degreeTerms% "08866 1;08869 -1;21900 -1;22806 -1;24828 -1;26829 -1;26457 -1;26902 -1;28228 -1;30816 -1;28169 -1;30575 -1;34871 -1;36850 -1;36813 -1;36907 -1;37911 -1;37972 -1;32259 -1;38170 -1;35018 -1;38209 -1;37079 -1;38743 -1;37169 -1;38784 -1;39183 -1;39261 -1;39339 -1;39430 -1;39508 -1;39599 -1;39690 -1;39795 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08869 B10560.0;21900 B10560.57;22806 B10560.5;24828 B10560.35;26829 B10560.6;26457 B10560.101;26902 B10560.7;28228 B10560.36;30816 B10560.8;28169 B10560.58;30575 B10560.13;34871 B10560.39;36850 B10560.14;36813 B10560.102;36907 B10560.15;37911 B10560.40;37972 B10560.16;32259 B10560.59;38170 B10560.100;35018 B10560.43;38209 B10560.22;37079 B10560.103;38743 B10560.110;37169 B10560.44;38784 B10560.24;39183 B10560.60;39261 B10560.29;39339 B10560.47;39430 B10560.30;39508 B10560.56;39599 B10560.31;39690 B10560.48;39795 B10560.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08866 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-125221) 8388608, degreeTerms% "08866 1;08868 -1;22522 -1;22989 -1;26569 -1;27036 -1;26767 -1;27112 -1;30921 -1;31074 -1;28169 -1;30575 -1;34871 -1;36850 -1;36813 -1;36907 -1;37911 -1;37972 -1;38256 -1;38343 -1;38826 -1;38869 -1;38909 -1;38952 -1;39026 -1;39117 -1;39183 -1;39261 -1;39339 -1;39430 -1;39508 -1;39599 -1;39690 -1;39795 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08868 B10560.0;22522 B10560.65;22989 B10560.9;26569 B10560.37;27036 B10560.123;26767 B10560.51;27112 B10560.11;30921 B10560.38;31074 B10560.12;28169 B10560.58;30575 B10560.13;34871 B10560.39;36850 B10560.14;36813 B10560.102;36907 B10560.15;37911 B10560.40;37972 B10560.16;38256 B10560.66;38343 B10560.25;38826 B10560.45;38869 B10560.26;38909 B10560.114;38952 B10560.112;39026 B10560.46;39117 B10560.28;39183 B10560.60;39261 B10560.29;39339 B10560.47;39430 B10560.30;39508 B10560.56;39599 B10560.31;39690 B10560.48;39795 B10560.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08866 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-167443) 4194304, degreeTerms% "08866 1;08867 -1;26532 -1;32106 -1;27669 -1;32303 -1;28523 -1;32693 -1;29792 -1;33269 -1;32259 -1;38170 -1;35018 -1;38209 -1;37079 -1;38743 -1;37169 -1;38784 -1;38256 -1;38343 -1;38826 -1;38869 -1;38909 -1;38952 -1;39026 -1;39117 -1;39183 -1;39261 -1;39339 -1;39430 -1;39508 -1;39599 -1;39690 -1;39795 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08867 B10560.0;26532 B10560.63;32106 B10560.17;27669 B10560.41;32303 B10560.18;28523 B10560.53;32693 B10560.19;29792 B10560.42;33269 B10560.20;32259 B10560.59;38170 B10560.100;35018 B10560.43;38209 B10560.22;37079 B10560.103;38743 B10560.110;37169 B10560.44;38784 B10560.24;38256 B10560.66;38343 B10560.25;38826 B10560.45;38869 B10560.26;38909 B10560.114;38952 B10560.112;39026 B10560.46;39117 B10560.28;39183 B10560.60;39261 B10560.29;39339 B10560.47;39430 B10560.30;39508 B10560.56;39599 B10560.31;39690 B10560.48;39795 B10560.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02959 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-7764459) 67108864, degreeTerms% "02959 1;02960 -1;08879 -1;10169 -1;10513 -1;11405 -1;12701 -1;13296 -1;13697 -1;14217 -1;13517 -1;14630 -1;14835 -1;15029 -1;14746 -1;14982 -1;15220 -1;15382 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02960 B10560.67;08879 B10560.98;10169 B10560.117;12701 B10560.121;13296 B10560.104;10513 B10560.97;11405 B10560.90;13697 B10560.126;14217 B10560.91;13517 B10560.76;14630 B10560.124;14746 B10560.78;14982 B10560.79;14835 B10560.80;15029 B10560.105;15220 B10560.82;15382 B10560.83"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02959 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-396055) 16777216, degreeTerms% "02959 1;02974 -1;05761 -1;10169 -1;07997 -1;11405 -1;07963 -1;13296 -1;10838 -1;14217 -1;10100 -1;14630 -1;13254 -1;15029 -1;11321 -1;14982 -1;14184 -1;15382 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02974 B10560.67;05761 B10560.84;07963 B10560.106;07997 B10560.107;10838 B10560.87;10100 B10560.125;11321 B10560.71;13254 B10560.108;14184 B10560.75;10169 B10560.117;13296 B10560.104;11405 B10560.90;14217 B10560.91;14630 B10560.124;14982 B10560.79;15029 B10560.105;15382 B10560.83"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02959 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-351689) 8388608, degreeTerms% "02959 1;02965 -1;06497 -1;10513 -1;07997 -1;11405 -1;10242 -1;13697 -1;10838 -1;14217 -1;12686 -1;14835 -1;13254 -1;15029 -1;13688 -1;15220 -1;14184 -1;15382 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02965 B10560.67;06497 B10560.96;07997 B10560.107;10242 B10560.127;10838 B10560.87;12686 B10560.72;13254 B10560.108;13688 B10560.118;14184 B10560.75;10513 B10560.97;11405 B10560.90;13697 B10560.126;14217 B10560.91;14835 B10560.80;15029 B10560.105;15220 B10560.82;15382 B10560.83"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02959 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-790181) 67108864, degreeTerms% "02959 1;02969 -1;06489 -1;12701 -1;07963 -1;13296 -1;10242 -1;13697 -1;10838 -1;14217 -1;10496 -1;14746 -1;11321 -1;14982 -1;13688 -1;15220 -1;14184 -1;15382 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02969 B10560.67;06489 B10560.92;07963 B10560.106;10242 B10560.127;10838 B10560.87;10496 B10560.70;11321 B10560.71;13688 B10560.118;14184 B10560.75;12701 B10560.121;13296 B10560.104;13697 B10560.126;14217 B10560.91;14746 B10560.78;14982 B10560.79;15220 B10560.82;15382 B10560.83"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02959 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-4439313) 67108864, degreeTerms% "02959 1;02962 -1;08700 -1;13517 -1;10100 -1;14630 -1;12686 -1;14835 -1;13254 -1;15029 -1;10496 -1;14746 -1;11321 -1;14982 -1;13688 -1;15220 -1;14184 -1;15382 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02962 B10560.67;08700 B10560.68;10100 B10560.125;10496 B10560.70;11321 B10560.71;12686 B10560.72;13254 B10560.108;13688 B10560.118;14184 B10560.75;13517 B10560.76;14630 B10560.124;14746 B10560.78;14982 B10560.79;14835 B10560.80;15029 B10560.105;15220 B10560.82;15382 B10560.83"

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
  DegreeReuse.fromVerified 4 ⟨1781, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08873 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1612019) 16777216, degreeTerms% "08873 1;08879 -1;17818 -1;19597 -1;19649 -1;20989 -1;22797 -1;26830 -1;26888 -1;30817 -1;22994 -1;27042 -1;27109 -1;31078 -1;30566 -1;36853 -1;36899 -1;37974 -1;32107 -1;32304 -1;32667 -1;33271 -1;38171 -1;38210 -1;38738 -1;38785 -1;38346 -1;38872 -1;38953 -1;39118 -1;39262 -1;39431 -1;39600 -1;39796 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08879 B10560.0;17818 B10560.1;19597 B10560.2;19649 B10560.3;20989 B10560.4;22797 B10560.5;26830 B10560.6;26888 B10560.7;30817 B10560.8;22994 B10560.9;27042 B10560.123;27109 B10560.11;31078 B10560.12;30566 B10560.13;36853 B10560.14;36899 B10560.15;37974 B10560.16;32107 B10560.17;32304 B10560.18;32667 B10560.19;33271 B10560.20;38171 B10560.100;38210 B10560.22;38738 B10560.23;38785 B10560.24;38346 B10560.25;38872 B10560.26;38953 B10560.27;39118 B10560.28;39262 B10560.29;39431 B10560.30;39600 B10560.31;39796 B10560.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10672
end
