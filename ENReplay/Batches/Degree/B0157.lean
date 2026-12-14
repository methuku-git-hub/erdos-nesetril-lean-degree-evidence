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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows09984
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751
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
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P054
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part019
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759
public import ENReplay.Keys.P018
public import ENReplay.Keys.P034

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows10048

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03221 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3001729) 67108864, degreeTerms% "03221 1;03222 -1;09092 -1;11202 -1;12832 -1;14725 -1;12962 -1;14861 -1;14493 -1;15201 -1;11200 -1;11826 -1;14721 -1;15487 -1;14859 -1;15508 -1;15198 -1;15679 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03222 B09984.68;09092 B09984.99;12832 B09984.89;12962 B09984.95;14493 B09984.122;11200 B09984.98;14721 B09984.91;14859 B09984.111;15198 B09984.92;11202 B09984.77;14725 B09984.78;14861 B09984.79;15201 B09984.121;11826 B09984.81;15487 B09984.82;15508 B09984.110;15679 B09984.84"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08465 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1217119) 33554432, degreeTerms% "08465 1;08471 -1;17718 -1;19188 -1;19197 -1;20880 -1;19257 -1;26267 -1;26281 -1;30393 -1;19284 -1;26361 -1;26376 -1;30622 -1;20912 -1;30703 -1;30707 -1;36962 -1;32540 -1;32738 -1;32759 -1;33861 -1;35041 -1;37199 -1;37204 -1;37543 -1;35078 -1;37384 -1;37391 -1;37598 -1;35821 -1;37692 -1;37695 -1;37814 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08471 B09984.33;17718 B09984.62;19188 B09984.2;19197 B09984.63;20880 B09984.4;19257 B09984.35;26267 B09984.6;26281 B09984.37;30393 B09984.8;19284 B09984.51;26361 B09984.10;26376 B09984.53;30622 B09984.12;20912 B09984.39;30703 B09984.14;30707 B09984.41;36962 B09984.16;32540 B09984.59;32738 B09984.18;32759 B09984.61;33861 B09984.20;35041 B09984.43;37199 B09984.22;37204 B09984.45;37543 B09984.24;35078 B09984.55;37384 B09984.26;37391 B09984.57;37598 B09984.28;35821 B09984.47;37692 B09984.104;37695 B09984.49;37814 B09984.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08465 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-223415) 33554432, degreeTerms% "08465 1;08470 -1;18484 -1;19188 -1;20376 -1;20880 -1;25823 -1;26267 -1;28946 -1;30393 -1;25899 -1;26361 -1;30474 -1;30622 -1;30575 -1;30703 -1;36907 -1;36962 -1;28681 -1;32738 -1;29931 -1;33861 -1;37115 -1;37199 -1;37508 -1;37543 -1;37306 -1;37384 -1;37567 -1;37598 -1;37641 -1;37692 -1;37749 -1;37814 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08470 B09984.33;18484 B09984.1;19188 B09984.2;20376 B09984.3;20880 B09984.4;25823 B09984.5;26267 B09984.6;28946 B09984.7;30393 B09984.8;25899 B09984.9;26361 B09984.10;30474 B09984.11;30622 B09984.12;30575 B09984.13;30703 B09984.14;36907 B09984.15;36962 B09984.16;28681 B09984.17;32738 B09984.18;29931 B09984.19;33861 B09984.20;37115 B09984.64;37199 B09984.22;37508 B09984.65;37543 B09984.24;37306 B09984.25;37384 B09984.26;37567 B09984.27;37598 B09984.28;37641 B09984.105;37692 B09984.104;37749 B09984.31;37814 B09984.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08465 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (717077) 67108864, degreeTerms% "08465 1;08469 -1;18511 -1;19197 -1;20376 -1;20880 -1;25837 -1;26281 -1;28946 -1;30393 -1;25914 -1;26376 -1;30474 -1;30622 -1;30582 -1;30707 -1;36907 -1;36962 -1;28699 -1;32759 -1;29931 -1;33861 -1;37125 -1;37204 -1;37508 -1;37543 -1;37313 -1;37391 -1;37567 -1;37598 -1;37644 -1;37695 -1;37749 -1;37814 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08469 B09984.33;18511 B09984.66;19197 B09984.63;20376 B09984.3;20880 B09984.4;25837 B09984.36;26281 B09984.37;28946 B09984.7;30393 B09984.8;25914 B09984.52;26376 B09984.53;30474 B09984.11;30622 B09984.12;30582 B09984.40;30707 B09984.41;36907 B09984.15;36962 B09984.16;28699 B09984.60;32759 B09984.61;29931 B09984.19;33861 B09984.20;37125 B09984.102;37204 B09984.45;37508 B09984.65;37543 B09984.24;37313 B09984.56;37391 B09984.57;37567 B09984.27;37598 B09984.28;37644 B09984.48;37695 B09984.49;37749 B09984.31;37814 B09984.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08465 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1916847) 33554432, degreeTerms% "08465 1;08468 -1;18857 -1;19257 -1;25823 -1;26267 -1;25837 -1;26281 -1;28946 -1;30393 -1;20853 -1;20912 -1;30575 -1;30703 -1;30582 -1;30707 -1;36907 -1;36962 -1;34923 -1;35041 -1;37115 -1;37199 -1;37125 -1;37204 -1;37508 -1;37543 -1;35722 -1;35821 -1;37641 -1;37692 -1;37644 -1;37695 -1;37749 -1;37814 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08468 B09984.33;18857 B09984.34;19257 B09984.35;25823 B09984.5;26267 B09984.6;25837 B09984.36;26281 B09984.37;28946 B09984.7;30393 B09984.8;20853 B09984.38;20912 B09984.39;30575 B09984.13;30703 B09984.14;30582 B09984.40;30707 B09984.41;36907 B09984.15;36962 B09984.16;34923 B09984.42;35041 B09984.43;37115 B09984.64;37199 B09984.22;37125 B09984.102;37204 B09984.45;37508 B09984.65;37543 B09984.24;35722 B09984.46;35821 B09984.47;37641 B09984.105;37692 B09984.104;37644 B09984.48;37695 B09984.49;37749 B09984.31;37814 B09984.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08465 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (4171371) 67108864, degreeTerms% "08465 1;08467 -1;18877 -1;19284 -1;25899 -1;26361 -1;25914 -1;26376 -1;30474 -1;30622 -1;20853 -1;20912 -1;30575 -1;30703 -1;30582 -1;30707 -1;36907 -1;36962 -1;34952 -1;35078 -1;37306 -1;37384 -1;37313 -1;37391 -1;37567 -1;37598 -1;35722 -1;35821 -1;37641 -1;37692 -1;37644 -1;37695 -1;37749 -1;37814 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08467 B09984.33;18877 B09984.50;19284 B09984.51;25899 B09984.9;26361 B09984.10;25914 B09984.52;26376 B09984.53;30474 B09984.11;30622 B09984.12;20853 B09984.38;20912 B09984.39;30575 B09984.13;30703 B09984.14;30582 B09984.40;30707 B09984.41;36907 B09984.15;36962 B09984.16;34952 B09984.54;35078 B09984.55;37306 B09984.25;37384 B09984.26;37313 B09984.56;37391 B09984.57;37567 B09984.27;37598 B09984.28;35722 B09984.46;35821 B09984.47;37641 B09984.105;37692 B09984.104;37644 B09984.48;37695 B09984.49;37749 B09984.31;37814 B09984.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08465 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (312163) 8388608, degreeTerms% "08465 1;08466 -1;28090 -1;32540 -1;28681 -1;32738 -1;28699 -1;32759 -1;29931 -1;33861 -1;34923 -1;35041 -1;37115 -1;37199 -1;37125 -1;37204 -1;37508 -1;37543 -1;34952 -1;35078 -1;37306 -1;37384 -1;37313 -1;37391 -1;37567 -1;37598 -1;35722 -1;35821 -1;37641 -1;37692 -1;37644 -1;37695 -1;37749 -1;37814 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08466 B09984.33;28090 B09984.58;32540 B09984.59;28681 B09984.17;32738 B09984.18;28699 B09984.60;32759 B09984.61;29931 B09984.19;33861 B09984.20;34923 B09984.42;35041 B09984.43;37115 B09984.64;37199 B09984.22;37125 B09984.102;37204 B09984.45;37508 B09984.65;37543 B09984.24;34952 B09984.54;35078 B09984.55;37306 B09984.25;37384 B09984.26;37313 B09984.56;37391 B09984.57;37567 B09984.27;37598 B09984.28;35722 B09984.46;35821 B09984.47;37641 B09984.105;37692 B09984.104;37644 B09984.48;37695 B09984.49;37749 B09984.31;37814 B09984.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03237 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1831671) 67108864, degreeTerms% "03237 1;03239 -1;08477 -1;10577 -2;11586 -1;11075 -1;13949 -2;14381 -1;11208 -1;14764 -2;15213 -1;11831 -1;15502 -2;15685 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03239 B09984.68;08477 B09984.69;10577 B09984.70;10577 B09984.71;11586 B09984.72;11075 B09984.73;13949 B09984.74;13949 B09984.75;14381 B09984.76;11208 B09984.77;14764 B09984.78;14764 B09984.79;15213 B09984.121;11831 B09984.81;15502 B09984.82;15502 B09984.110;15685 B09984.84"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03237 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-817887) 33554432, degreeTerms% "03237 1;03243 -1;06732 -1;10577 -1;08121 -1;11586 -1;10575 -1;13949 -1;11585 -1;14381 -1;12851 -1;14764 -1;14509 -1;15213 -1;14760 -1;15502 -1;15210 -1;15685 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03243 B09984.107;06732 B09984.85;08121 B09984.86;10575 B09984.87;11585 B09984.88;10577 B09984.70;11586 B09984.72;13949 B09984.74;14381 B09984.76;12851 B09984.89;14509 B09984.122;14760 B09984.91;15210 B09984.92;14764 B09984.78;15213 B09984.121;15502 B09984.82;15685 B09984.84"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-817887) 33554432, degreeTerms% "03237 1;03243 -1;06732 -1;10577 -1;08121 -1;11586 -1;10575 -1;13949 -1;11585 -1;14381 -1;12851 -1;14764 -1;14509 -1;15213 -1;14760 -1;15502 -1;15210 -1;15685 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03237 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1827959) 33554432, degreeTerms% "03237 1;03240 -1;08475 -1;11075 -1;10575 -2;13949 -2;11585 -1;14381 -1;11206 -1;11831 -1;14760 -2;15502 -2;15210 -1;15685 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03240 B09984.68;08475 B09984.97;10575 B09984.87;10575 B09984.94;11585 B09984.88;11075 B09984.73;13949 B09984.74;13949 B09984.75;14381 B09984.76;11206 B09984.98;14760 B09984.91;14760 B09984.111;15210 B09984.92;11831 B09984.81;15502 B09984.82;15502 B09984.110;15685 B09984.84"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03237 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1108521) 67108864, degreeTerms% "03237 1;03238 -1;09097 -1;11208 -1;12851 -2;14764 -2;14509 -1;15213 -1;11206 -1;11831 -1;14760 -2;15502 -2;15210 -1;15685 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03238 B09984.68;09097 B09984.99;12851 B09984.89;12851 B09984.95;14509 B09984.122;11206 B09984.98;14760 B09984.91;14760 B09984.111;15210 B09984.92;11208 B09984.77;14764 B09984.78;14764 B09984.79;15213 B09984.121;11831 B09984.81;15502 B09984.82;15502 B09984.110;15685 B09984.84"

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
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08472 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-596673) 16777216, degreeTerms% "08472 1;08477 -1;17719 -1;19191 -2;20881 -1;19258 -1;26271 -2;30394 -1;19285 -1;26364 -2;30624 -1;20913 -1;30705 -2;36963 -1;32541 -1;32741 -2;33862 -1;35042 -1;37201 -2;37544 -1;35079 -1;37386 -2;37600 -1;35822 -1;37694 -2;37815 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08477 B09984.33;17719 B09984.62;19191 B09984.2;19191 B09984.63;20881 B09984.4;19258 B09984.35;26271 B09984.6;26271 B09984.37;30394 B09984.8;19285 B09984.51;26364 B09984.10;26364 B09984.53;30624 B09984.12;20913 B09984.39;30705 B09984.14;30705 B09984.41;36963 B09984.16;32541 B09984.59;32741 B09984.18;32741 B09984.61;33862 B09984.20;35042 B09984.43;37201 B09984.22;37201 B09984.45;37544 B09984.24;35079 B09984.55;37386 B09984.26;37386 B09984.57;37600 B09984.28;35822 B09984.47;37694 B09984.104;37694 B09984.123;37815 B09984.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08472 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (161037) 8388608, degreeTerms% "08472 1;08476 -1;18490 -1;19191 -1;20378 -1;20881 -1;25827 -1;26271 -1;28947 -1;30394 -1;25902 -1;26364 -1;30477 -1;30624 -1;30577 -1;30705 -1;36908 -1;36963 -1;28684 -1;32741 -1;29932 -1;33862 -1;37117 -1;37201 -1;37509 -1;37544 -1;37308 -1;37386 -1;37569 -1;37600 -1;37643 -1;37694 -1;37750 -1;37815 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08476 B09984.0;18490 B09984.1;19191 B09984.2;20378 B09984.3;20881 B09984.4;25827 B09984.5;26271 B09984.6;28947 B09984.7;30394 B09984.8;25902 B09984.9;26364 B09984.10;30477 B09984.11;30624 B09984.12;30577 B09984.13;30705 B09984.14;36908 B09984.15;36963 B09984.16;28684 B09984.17;32741 B09984.18;29932 B09984.19;33862 B09984.20;37117 B09984.64;37201 B09984.22;37509 B09984.65;37544 B09984.24;37308 B09984.25;37386 B09984.26;37569 B09984.27;37600 B09984.28;37643 B09984.105;37694 B09984.104;37750 B09984.31;37815 B09984.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (161037) 8388608, degreeTerms% "08472 1;08476 -1;18490 -1;19191 -1;20378 -1;20881 -1;25827 -1;26271 -1;28947 -1;30394 -1;25902 -1;26364 -1;30477 -1;30624 -1;30577 -1;30705 -1;36908 -1;36963 -1;28684 -1;32741 -1;29932 -1;33862 -1;37117 -1;37201 -1;37509 -1;37544 -1;37308 -1;37386 -1;37569 -1;37600 -1;37643 -1;37694 -1;37750 -1;37815 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08472 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2447405) 33554432, degreeTerms% "08472 1;08475 -1;18858 -1;19258 -1;25827 -2;26271 -2;28947 -1;30394 -1;20854 -1;20913 -1;30577 -2;30705 -2;36908 -1;36963 -1;34924 -1;35042 -1;37117 -2;37201 -2;37509 -1;37544 -1;35723 -1;35822 -1;37643 -2;37694 -2;37750 -1;37815 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08475 B09984.33;18858 B09984.34;19258 B09984.35;25827 B09984.5;26271 B09984.6;25827 B09984.36;26271 B09984.37;28947 B09984.7;30394 B09984.8;20854 B09984.38;20913 B09984.39;30577 B09984.13;30705 B09984.14;30577 B09984.40;30705 B09984.41;36908 B09984.15;36963 B09984.16;34924 B09984.42;35042 B09984.43;37117 B09984.64;37201 B09984.22;37117 B09984.102;37201 B09984.45;37509 B09984.65;37544 B09984.24;35723 B09984.46;35822 B09984.47;37643 B09984.105;37694 B09984.104;37643 B09984.124;37694 B09984.123;37750 B09984.31;37815 B09984.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10048
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10064

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08472 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1848851) 67108864, degreeTerms% "08472 1;08474 -1;18878 -1;19285 -1;25902 -2;26364 -2;30477 -1;30624 -1;20854 -1;20913 -1;30577 -2;30705 -2;36908 -1;36963 -1;34953 -1;35079 -1;37308 -2;37386 -2;37569 -1;37600 -1;35723 -1;35822 -1;37643 -2;37694 -2;37750 -1;37815 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08474 B09984.33;18878 B09984.50;19285 B09984.51;25902 B09984.9;26364 B09984.10;25902 B09984.52;26364 B09984.53;30477 B09984.11;30624 B09984.12;20854 B09984.38;20913 B09984.39;30577 B09984.13;30705 B09984.14;30577 B09984.40;30705 B09984.41;36908 B09984.15;36963 B09984.16;34953 B09984.54;35079 B09984.55;37308 B09984.25;37386 B09984.26;37308 B09984.56;37386 B09984.57;37569 B09984.27;37600 B09984.28;35723 B09984.46;35822 B09984.47;37643 B09984.105;37694 B09984.104;37643 B09984.124;37694 B09984.123;37750 B09984.31;37815 B09984.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08472 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (3251245) 67108864, degreeTerms% "08472 1;08473 -1;28091 -1;32541 -1;28684 -2;32741 -2;29932 -1;33862 -1;34924 -1;35042 -1;37117 -2;37201 -2;37509 -1;37544 -1;34953 -1;35079 -1;37308 -2;37386 -2;37569 -1;37600 -1;35723 -1;35822 -1;37643 -2;37694 -2;37750 -1;37815 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08473 B09984.33;28091 B09984.58;32541 B09984.59;28684 B09984.17;32741 B09984.18;28684 B09984.60;32741 B09984.61;29932 B09984.19;33862 B09984.20;34924 B09984.42;35042 B09984.43;37117 B09984.64;37201 B09984.22;37117 B09984.102;37201 B09984.45;37509 B09984.65;37544 B09984.24;34953 B09984.54;35079 B09984.55;37308 B09984.25;37386 B09984.26;37308 B09984.56;37386 B09984.57;37569 B09984.27;37600 B09984.28;35723 B09984.46;35822 B09984.47;37643 B09984.105;37694 B09984.104;37643 B09984.124;37694 B09984.123;37750 B09984.31;37815 B09984.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03531 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-287359) 16777216, degreeTerms% "03531 1;03535 -1;08483 -1;11261 -1;11306 -1;11836 -1;11346 -2;14886 -2;14961 -2;15514 -2;11863 -1;15570 -1;15613 -1;15837 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03535 B09984.125;08483 B09984.126;11261 B09984.127;11306 B09984.128;11836 B09984.129;11346 B09984.130;14886 B09984.131;14961 B09984.132;15514 B09984.133;11346 B09984.134;14886 B09984.135;14961 B09984.136;15514 B09984.137;11863 B09984.138;15570 B09984.139;15613 B09984.140;15837 B09984.141"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03531 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-315659) 67108864, degreeTerms% "03531 1;03534 -1;09182 -1;11261 -1;11484 -1;11836 -1;13665 -2;14886 -2;15130 -2;15514 -2;15242 -1;15570 -1;15801 -1;15837 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03534 B09984.125;09182 B09984.142;11261 B09984.127;11484 B09984.143;11836 B09984.129;13665 B09984.144;14886 B09984.131;15130 B09984.145;15514 B09984.133;13665 B09984.146;14886 B09984.135;15130 B09984.147;15514 B09984.137;15242 B09984.148;15570 B09984.139;15801 B09984.149;15837 B09984.141"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03531 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-686015) 67108864, degreeTerms% "03531 1;03533 -1;09302 -1;11306 -1;11484 -1;11836 -1;13806 -2;14961 -2;15130 -2;15514 -2;15254 -1;15613 -1;15801 -1;15837 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03533 B09984.125;09302 B09984.150;11306 B09984.128;11484 B09984.143;11836 B09984.129;13806 B09984.151;14961 B09984.132;15130 B09984.145;15514 B09984.133;13806 B09984.152;14961 B09984.136;15130 B09984.147;15514 B09984.137;15254 B09984.153;15613 B09984.140;15801 B09984.149;15837 B09984.141"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03531 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-674213) 67108864, degreeTerms% "03531 1;03532 -1;09323 -1;11346 -1;13665 -1;14886 -1;13806 -1;14961 -1;15130 -1;15514 -1;11599 -1;11863 -1;15242 -1;15570 -1;15254 -1;15613 -1;15801 -1;15837 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03532 B09984.154;09323 B09984.155;11346 B09984.130;13665 B09984.144;14886 B09984.131;13806 B09984.151;14961 B09984.132;15130 B09984.145;15514 B09984.133;11599 B09984.156;11863 B09984.138;15242 B09984.148;15570 B09984.139;15254 B09984.153;15613 B09984.140;15801 B09984.149;15837 B09984.141"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-674213) 67108864, degreeTerms% "03531 1;03532 -1;09323 -1;11346 -1;13665 -1;14886 -1;13806 -1;14961 -1;15130 -1;15514 -1;11599 -1;11863 -1;15242 -1;15570 -1;15254 -1;15613 -1;15801 -1;15837 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08478 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3515449) 67108864, degreeTerms% "08478 1;08483 -1;17720 -1;19293 -1;19301 -1;20914 -1;19308 -2;26382 -2;26394 -2;30710 -2;20920 -1;30720 -1;30728 -1;36989 -1;34700 -1;35087 -1;35096 -1;35825 -1;35117 -2;37449 -2;37461 -2;37761 -2;35846 -1;37774 -1;37782 -1;37836 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08483 B09984.126;17720 B09984.157;19293 B09984.158;19301 B09984.159;20914 B09984.160;19308 B09984.161;26382 B09984.162;26394 B09984.163;30710 B09984.164;19308 B09984.165;26382 B09984.166;26394 B09984.167;30710 B09984.168;20920 B09984.169;30720 B09984.170;30728 B09984.171;36989 B09984.172;34700 B09984.173;35087 B09984.174;35096 B09984.175;35825 B09984.176;35117 B09984.177;37449 B09984.178;37461 B09984.179;37761 B09984.180;35117 B09984.181;37449 B09984.182;37461 B09984.183;37761 B09984.184;35846 B09984.185;37774 B09984.186;37782 B09984.187;37836 B09984.188"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08478 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-65433) 4194304, degreeTerms% "08478 1;08482 -1;18886 -1;19293 -1;20857 -1;20914 -1;25920 -2;26382 -2;30585 -2;30710 -2;30597 -1;30720 -1;36964 -1;36989 -1;34961 -1;35087 -1;35726 -1;35825 -1;37394 -2;37449 -2;37696 -2;37761 -2;37709 -1;37774 -1;37816 -1;37836 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08482 B09984.126;18886 B09984.189;19293 B09984.158;20857 B09984.190;20914 B09984.160;25920 B09984.191;26382 B09984.162;30585 B09984.192;30710 B09984.164;25920 B09984.193;26382 B09984.166;30585 B09984.194;30710 B09984.168;30597 B09984.195;30720 B09984.170;36964 B09984.196;36989 B09984.172;34961 B09984.197;35087 B09984.174;35726 B09984.198;35825 B09984.176;37394 B09984.199;37449 B09984.178;37696 B09984.200;37761 B09984.180;37394 B09984.201;37449 B09984.182;37696 B09984.202;37761 B09984.184;37709 B09984.203;37774 B09984.186;37816 B09984.204;37836 B09984.188"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08478 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-259877) 16777216, degreeTerms% "08478 1;08481 -1;18893 -1;19301 -1;20857 -1;20914 -1;25931 -2;26394 -2;30585 -2;30710 -2;30604 -1;30728 -1;36964 -1;36989 -1;34969 -1;35096 -1;35726 -1;35825 -1;37406 -2;37461 -2;37696 -2;37761 -2;37717 -1;37782 -1;37816 -1;37836 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08481 B09984.126;18893 B09984.205;19301 B09984.159;20857 B09984.190;20914 B09984.160;25931 B09984.206;26394 B09984.163;30585 B09984.192;30710 B09984.164;25931 B09984.207;26394 B09984.167;30585 B09984.194;30710 B09984.168;30604 B09984.208;30728 B09984.171;36964 B09984.196;36989 B09984.172;34969 B09984.209;35096 B09984.175;35726 B09984.198;35825 B09984.176;37406 B09984.210;37461 B09984.179;37696 B09984.200;37761 B09984.180;37406 B09984.211;37461 B09984.183;37696 B09984.202;37761 B09984.184;37717 B09984.212;37782 B09984.187;37816 B09984.204;37836 B09984.188"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08478 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-218651) 67108864, degreeTerms% "08478 1;08480 -1;18899 -1;19308 -1;25920 -1;26382 -1;25931 -1;26394 -1;30585 -1;30710 -1;20865 -1;20920 -1;30597 -1;30720 -1;30604 -1;30728 -1;36964 -1;36989 -1;34982 -1;35117 -1;37394 -1;37449 -1;37406 -1;37461 -1;37696 -1;37761 -1;35740 -1;35846 -1;37709 -1;37774 -1;37717 -1;37782 -1;37816 -1;37836 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08480 B09984.213;18899 B09984.214;19308 B09984.161;25920 B09984.191;26382 B09984.162;25931 B09984.206;26394 B09984.163;30585 B09984.192;30710 B09984.164;20865 B09984.215;20920 B09984.169;30597 B09984.195;30720 B09984.170;30604 B09984.208;30728 B09984.171;36964 B09984.196;36989 B09984.172;34982 B09984.216;35117 B09984.177;37394 B09984.199;37449 B09984.178;37406 B09984.210;37461 B09984.179;37696 B09984.200;37761 B09984.180;35740 B09984.217;35846 B09984.185;37709 B09984.203;37774 B09984.186;37717 B09984.212;37782 B09984.187;37816 B09984.204;37836 B09984.188"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-218651) 67108864, degreeTerms% "08478 1;08480 -1;18899 -1;19308 -1;25920 -1;26382 -1;25931 -1;26394 -1;30585 -1;30710 -1;20865 -1;20920 -1;30597 -1;30720 -1;30604 -1;30728 -1;36964 -1;36989 -1;34982 -1;35117 -1;37394 -1;37449 -1;37406 -1;37461 -1;37696 -1;37761 -1;35740 -1;35846 -1;37709 -1;37774 -1;37717 -1;37782 -1;37816 -1;37836 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08478 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-242109) 8388608, degreeTerms% "08478 1;08479 -1;34685 -1;34700 -1;34961 -1;35087 -1;34969 -1;35096 -1;35726 -1;35825 -1;34982 -2;35117 -2;37394 -2;37449 -2;37406 -2;37461 -2;37696 -2;37761 -2;35740 -1;35846 -1;37709 -1;37774 -1;37717 -1;37782 -1;37816 -1;37836 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08479 B09984.126;34685 B09984.218;34700 B09984.173;34961 B09984.197;35087 B09984.174;34969 B09984.209;35096 B09984.175;35726 B09984.198;35825 B09984.176;34982 B09984.216;35117 B09984.177;37394 B09984.199;37449 B09984.178;37406 B09984.210;37461 B09984.179;37696 B09984.200;37761 B09984.180;34982 B09984.219;35117 B09984.181;37394 B09984.201;37449 B09984.182;37406 B09984.211;37461 B09984.183;37696 B09984.202;37761 B09984.184;35740 B09984.217;35846 B09984.185;37709 B09984.203;37774 B09984.186;37717 B09984.212;37782 B09984.187;37816 B09984.204;37836 B09984.188"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03544 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-556399) 33554432, degreeTerms% "03544 1;03547 -1;08488 -1;11267 -2;11840 -1;11352 -2;14898 -4;15519 -2;11868 -1;15581 -2;15842 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03547 B09984.125;08488 B09984.126;11267 B09984.127;11267 B09984.128;11840 B09984.129;11352 B09984.130;14898 B09984.131;14898 B09984.132;15519 B09984.133;11352 B09984.134;14898 B09984.135;14898 B09984.136;15519 B09984.137;11868 B09984.138;15581 B09984.139;15581 B09984.140;15842 B09984.141"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03544 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-197987) 67108864, degreeTerms% "03544 1;03546 -1;09201 -1;11267 -1;11503 -1;11840 -1;13705 -2;14898 -2;15156 -2;15519 -2;15248 -1;15581 -1;15806 -1;15842 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03546 B09984.220;09201 B09984.142;11267 B09984.127;11503 B09984.143;11840 B09984.129;13705 B09984.144;14898 B09984.131;15156 B09984.145;15519 B09984.133;13705 B09984.146;14898 B09984.135;15156 B09984.147;15519 B09984.137;15248 B09984.221;15581 B09984.139;15806 B09984.222;15842 B09984.141"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-197987) 67108864, degreeTerms% "03544 1;03546 -1;09201 -1;11267 -1;11503 -1;11840 -1;13705 -2;14898 -2;15156 -2;15519 -2;15248 -1;15581 -1;15806 -1;15842 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows10064
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10080

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03544 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-210201) 67108864, degreeTerms% "03544 1;03545 -1;09329 -1;11352 -1;13705 -2;14898 -2;15156 -1;15519 -1;11604 -1;11868 -1;15248 -2;15581 -2;15806 -1;15842 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03545 B09984.154;09329 B09984.155;11352 B09984.130;13705 B09984.144;14898 B09984.131;13705 B09984.151;14898 B09984.132;15156 B09984.145;15519 B09984.133;11604 B09984.156;11868 B09984.138;15248 B09984.221;15581 B09984.139;15248 B09984.153;15581 B09984.140;15806 B09984.222;15842 B09984.141"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-210201) 67108864, degreeTerms% "03544 1;03545 -1;09329 -1;11352 -1;13705 -2;14898 -2;15156 -1;15519 -1;11604 -1;11868 -1;15248 -2;15581 -2;15806 -1;15842 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08484 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-96423) 8388608, degreeTerms% "08484 1;08488 -1;17721 -1;19294 -2;20915 -1;19309 -2;26384 -4;30711 -2;20921 -1;30722 -2;36990 -1;34701 -1;35088 -2;35826 -1;35118 -2;37450 -4;37762 -2;35847 -1;37775 -2;37837 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08488 B09984.126;17721 B09984.157;19294 B09984.158;19294 B09984.159;20915 B09984.160;19309 B09984.161;26384 B09984.162;26384 B09984.163;30711 B09984.164;19309 B09984.165;26384 B09984.166;26384 B09984.167;30711 B09984.168;20921 B09984.169;30722 B09984.170;30722 B09984.171;36990 B09984.172;34701 B09984.173;35088 B09984.174;35088 B09984.175;35826 B09984.176;35118 B09984.177;37450 B09984.178;37450 B09984.179;37762 B09984.180;35118 B09984.181;37450 B09984.182;37450 B09984.183;37762 B09984.184;35847 B09984.185;37775 B09984.186;37775 B09984.187;37837 B09984.188"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08484 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-130821) 33554432, degreeTerms% "08484 1;08487 -1;18887 -1;19294 -1;20858 -1;20915 -1;25922 -2;26384 -2;30586 -2;30711 -2;30598 -1;30722 -1;36965 -1;36990 -1;34962 -1;35088 -1;35727 -1;35826 -1;37395 -2;37450 -2;37697 -2;37762 -2;37710 -1;37775 -1;37817 -1;37837 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08487 B09984.223;18887 B09984.189;19294 B09984.158;20858 B09984.190;20915 B09984.160;25922 B09984.191;26384 B09984.162;30586 B09984.192;30711 B09984.164;25922 B09984.193;26384 B09984.166;30586 B09984.194;30711 B09984.168;30598 B09984.195;30722 B09984.170;36965 B09984.196;36990 B09984.172;34962 B09984.197;35088 B09984.174;35727 B09984.198;35826 B09984.176;37395 B09984.199;37450 B09984.178;37697 B09984.200;37762 B09984.180;37395 B09984.201;37450 B09984.182;37697 B09984.202;37762 B09984.184;37710 B09984.203;37775 B09984.186;37817 B09984.204;37837 B09984.188"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-130821) 33554432, degreeTerms% "08484 1;08487 -1;18887 -1;19294 -1;20858 -1;20915 -1;25922 -2;26384 -2;30586 -2;30711 -2;30598 -1;30722 -1;36965 -1;36990 -1;34962 -1;35088 -1;35727 -1;35826 -1;37395 -2;37450 -2;37697 -2;37762 -2;37710 -1;37775 -1;37817 -1;37837 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08484 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-101005) 67108864, degreeTerms% "08484 1;08486 -1;18900 -1;19309 -1;25922 -2;26384 -2;30586 -1;30711 -1;20866 -1;20921 -1;30598 -2;30722 -2;36965 -1;36990 -1;34983 -1;35118 -1;37395 -2;37450 -2;37697 -1;37762 -1;35741 -1;35847 -1;37710 -2;37775 -2;37817 -1;37837 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08486 B09984.213;18900 B09984.214;19309 B09984.161;25922 B09984.191;26384 B09984.162;25922 B09984.206;26384 B09984.163;30586 B09984.192;30711 B09984.164;20866 B09984.215;20921 B09984.169;30598 B09984.195;30722 B09984.170;30598 B09984.208;30722 B09984.171;36965 B09984.196;36990 B09984.172;34983 B09984.216;35118 B09984.177;37395 B09984.199;37450 B09984.178;37395 B09984.210;37450 B09984.179;37697 B09984.200;37762 B09984.180;35741 B09984.217;35847 B09984.185;37710 B09984.203;37775 B09984.186;37710 B09984.212;37775 B09984.187;37817 B09984.204;37837 B09984.188"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-101005) 67108864, degreeTerms% "08484 1;08486 -1;18900 -1;19309 -1;25922 -2;26384 -2;30586 -1;30711 -1;20866 -1;20921 -1;30598 -2;30722 -2;36965 -1;36990 -1;34983 -1;35118 -1;37395 -2;37450 -2;37697 -1;37762 -1;35741 -1;35847 -1;37710 -2;37775 -2;37817 -1;37837 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08484 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1748727) 67108864, degreeTerms% "08484 1;08485 -1;34686 -1;34701 -1;34962 -2;35088 -2;35727 -1;35826 -1;34983 -2;35118 -2;37395 -4;37450 -4;37697 -2;37762 -2;35741 -1;35847 -1;37710 -2;37775 -2;37817 -1;37837 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08485 B09984.126;34686 B09984.218;34701 B09984.173;34962 B09984.197;35088 B09984.174;34962 B09984.209;35088 B09984.175;35727 B09984.198;35826 B09984.176;34983 B09984.216;35118 B09984.177;37395 B09984.199;37450 B09984.178;37395 B09984.210;37450 B09984.179;37697 B09984.200;37762 B09984.180;34983 B09984.219;35118 B09984.181;37395 B09984.201;37450 B09984.182;37395 B09984.211;37450 B09984.183;37697 B09984.202;37762 B09984.184;35741 B09984.217;35847 B09984.185;37710 B09984.203;37775 B09984.186;37710 B09984.212;37775 B09984.187;37817 B09984.204;37837 B09984.188"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03557 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2190553) 67108864, degreeTerms% "03557 1;03560 -1;08493 -1;11274 -2;11313 -2;11846 -2;14891 -1;14905 -2;15526 -2;14966 -1;15532 -2;15847 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03560 B09984.125;08493 B09984.126;11274 B09984.127;11313 B09984.128;11846 B09984.129;11274 B09984.130;14891 B09984.131;14905 B09984.224;15526 B09984.133;11313 B09984.134;14905 B09984.135;14966 B09984.136;15532 B09984.137;11846 B09984.138;15526 B09984.139;15532 B09984.140;15847 B09984.141"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03557 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-151797) 16777216, degreeTerms% "03557 1;03559 -1;09208 -1;11274 -1;11522 -1;11846 -1;13685 -1;14891 -1;15180 -2;15526 -2;13712 -1;14905 -1;15187 -1;15532 -1;15811 -1;15847 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03559 B09984.225;09208 B09984.142;11274 B09984.127;11522 B09984.143;11846 B09984.129;13685 B09984.144;14891 B09984.131;15180 B09984.145;15526 B09984.133;13712 B09984.146;14905 B09984.135;15187 B09984.147;15532 B09984.137;15180 B09984.221;15526 B09984.139;15811 B09984.222;15847 B09984.141"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03557 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-99371) 8388608, degreeTerms% "03557 1;03558 -1;09309 -1;11313 -1;11522 -1;11846 -1;13712 -1;14905 -1;15180 -1;15526 -1;13812 -1;14966 -1;15187 -2;15532 -2;15811 -1;15847 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03558 B09984.225;09309 B09984.150;11313 B09984.128;11522 B09984.143;11846 B09984.129;13712 B09984.226;14905 B09984.224;15180 B09984.145;15526 B09984.133;13812 B09984.152;14966 B09984.136;15187 B09984.147;15532 B09984.137;15187 B09984.153;15532 B09984.140;15811 B09984.222;15847 B09984.141"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03557 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-151797) 16777216, degreeTerms% "03557 1;03559 -1;09208 -1;11274 -1;13685 -1;14891 -1;13712 -1;14905 -1;15180 -2;15526 -2;11522 -1;11846 -1;15187 -1;15532 -1;15811 -1;15847 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03559 B09984.225;09208 B09984.142;11274 B09984.127;11522 B09984.143;11846 B09984.129;13685 B09984.144;14891 B09984.131;15180 B09984.145;15526 B09984.133;13712 B09984.146;14905 B09984.135;15187 B09984.147;15532 B09984.137;15180 B09984.221;15526 B09984.139;15811 B09984.222;15847 B09984.141"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03557 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-99371) 8388608, degreeTerms% "03557 1;03558 -1;09309 -1;11313 -1;13712 -1;14905 -1;13812 -1;14966 -1;15187 -2;15532 -2;11522 -1;11846 -1;15180 -1;15526 -1;15811 -1;15847 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03558 B09984.225;09309 B09984.150;11313 B09984.128;11522 B09984.143;11846 B09984.129;13712 B09984.226;14905 B09984.224;15180 B09984.145;15526 B09984.133;13812 B09984.152;14966 B09984.136;15187 B09984.147;15532 B09984.137;15187 B09984.153;15532 B09984.140;15811 B09984.222;15847 B09984.141"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08489 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (672041) 67108864, degreeTerms% "08489 1;08493 -1;17722 -1;19295 -2;19302 -2;20916 -2;26383 -1;26385 -2;30712 -2;26395 -1;30713 -2;36991 -1;34703 -1;35091 -2;35099 -2;35829 -2;37451 -1;37452 -2;37763 -2;37462 -1;37764 -2;37838 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08493 B09984.126;17722 B09984.157;19295 B09984.158;19302 B09984.159;20916 B09984.160;19295 B09984.161;26383 B09984.162;26385 B09984.227;30712 B09984.164;19302 B09984.165;26385 B09984.166;26395 B09984.167;30713 B09984.168;20916 B09984.169;30712 B09984.170;30713 B09984.171;36991 B09984.172;34703 B09984.173;35091 B09984.174;35099 B09984.175;35829 B09984.176;35091 B09984.177;37451 B09984.178;37452 B09984.228;37763 B09984.180;35099 B09984.181;37452 B09984.182;37462 B09984.183;37764 B09984.184;35829 B09984.185;37763 B09984.186;37764 B09984.187;37838 B09984.188"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08489 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (392279) 33554432, degreeTerms% "08489 1;08492 -1;18888 -1;19295 -1;20859 -1;20916 -1;25921 -1;26383 -1;30587 -2;30712 -2;25923 -1;26385 -1;30588 -1;30713 -1;36966 -1;36991 -1;34964 -1;35091 -1;35729 -1;35829 -1;37396 -1;37451 -1;37698 -2;37763 -2;37397 -1;37452 -1;37699 -1;37764 -1;37818 -1;37838 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08492 B09984.229;18888 B09984.189;19295 B09984.158;20859 B09984.190;20916 B09984.160;25921 B09984.191;26383 B09984.162;30587 B09984.192;30712 B09984.164;25923 B09984.193;26385 B09984.166;30588 B09984.194;30713 B09984.168;30587 B09984.195;30712 B09984.170;36966 B09984.196;36991 B09984.172;34964 B09984.197;35091 B09984.174;35729 B09984.198;35829 B09984.176;37396 B09984.199;37451 B09984.178;37698 B09984.200;37763 B09984.180;37397 B09984.201;37452 B09984.182;37699 B09984.202;37764 B09984.184;37698 B09984.203;37763 B09984.186;37818 B09984.204;37838 B09984.188"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08489 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (210563) 33554432, degreeTerms% "08489 1;08491 -1;18894 -1;19302 -1;20859 -1;20916 -1;25923 -1;26385 -1;30587 -1;30712 -1;25932 -1;26395 -1;30588 -2;30713 -2;36966 -1;36991 -1;34971 -1;35099 -1;35729 -1;35829 -1;37397 -1;37452 -1;37698 -1;37763 -1;37407 -1;37462 -1;37699 -2;37764 -2;37818 -1;37838 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08491 B09984.229;18894 B09984.205;19302 B09984.159;20859 B09984.190;20916 B09984.160;25923 B09984.230;26385 B09984.227;30587 B09984.192;30712 B09984.164;25932 B09984.207;26395 B09984.167;30588 B09984.194;30713 B09984.168;30588 B09984.208;30713 B09984.171;36966 B09984.196;36991 B09984.172;34971 B09984.209;35099 B09984.175;35729 B09984.198;35829 B09984.176;37397 B09984.231;37452 B09984.228;37698 B09984.200;37763 B09984.180;37407 B09984.211;37462 B09984.183;37699 B09984.202;37764 B09984.184;37699 B09984.212;37764 B09984.187;37818 B09984.204;37838 B09984.188"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10080
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10096

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08489 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (392279) 33554432, degreeTerms% "08489 1;08492 -1;18888 -1;19295 -1;25921 -1;26383 -1;25923 -1;26385 -1;30587 -2;30712 -2;20859 -1;20916 -1;30588 -1;30713 -1;36966 -1;36991 -1;34964 -1;35091 -1;37396 -1;37451 -1;37397 -1;37452 -1;37698 -2;37763 -2;35729 -1;35829 -1;37699 -1;37764 -1;37818 -1;37838 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08492 B09984.229;18888 B09984.189;19295 B09984.158;20859 B09984.190;20916 B09984.160;25921 B09984.191;26383 B09984.162;30587 B09984.192;30712 B09984.164;25923 B09984.193;26385 B09984.166;30588 B09984.194;30713 B09984.168;30587 B09984.195;30712 B09984.170;36966 B09984.196;36991 B09984.172;34964 B09984.197;35091 B09984.174;35729 B09984.198;35829 B09984.176;37396 B09984.199;37451 B09984.178;37698 B09984.200;37763 B09984.180;37397 B09984.201;37452 B09984.182;37699 B09984.202;37764 B09984.184;37698 B09984.203;37763 B09984.186;37818 B09984.204;37838 B09984.188"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08489 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (210563) 33554432, degreeTerms% "08489 1;08491 -1;18894 -1;19302 -1;25923 -1;26385 -1;25932 -1;26395 -1;30588 -2;30713 -2;20859 -1;20916 -1;30587 -1;30712 -1;36966 -1;36991 -1;34971 -1;35099 -1;37397 -1;37452 -1;37407 -1;37462 -1;37699 -2;37764 -2;35729 -1;35829 -1;37698 -1;37763 -1;37818 -1;37838 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08491 B09984.229;18894 B09984.205;19302 B09984.159;20859 B09984.190;20916 B09984.160;25923 B09984.230;26385 B09984.227;30587 B09984.192;30712 B09984.164;25932 B09984.207;26395 B09984.167;30588 B09984.194;30713 B09984.168;30588 B09984.208;30713 B09984.171;36966 B09984.196;36991 B09984.172;34971 B09984.209;35099 B09984.175;35729 B09984.198;35829 B09984.176;37397 B09984.231;37452 B09984.228;37698 B09984.200;37763 B09984.180;37407 B09984.211;37462 B09984.183;37699 B09984.202;37764 B09984.184;37699 B09984.212;37764 B09984.187;37818 B09984.204;37838 B09984.188"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08489 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-321269) 33554432, degreeTerms% "08489 1;08490 -1;34688 -1;34703 -1;34964 -2;35091 -2;34971 -2;35099 -2;35729 -2;35829 -2;37396 -1;37451 -1;37397 -2;37452 -2;37698 -2;37763 -2;37407 -1;37462 -1;37699 -2;37764 -2;37818 -1;37838 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08490 B09984.126;34688 B09984.218;34703 B09984.173;34964 B09984.197;35091 B09984.174;34971 B09984.209;35099 B09984.175;35729 B09984.198;35829 B09984.176;34964 B09984.216;35091 B09984.177;37396 B09984.199;37451 B09984.178;37397 B09984.231;37452 B09984.228;37698 B09984.200;37763 B09984.180;34971 B09984.219;35099 B09984.181;37397 B09984.201;37452 B09984.182;37407 B09984.211;37462 B09984.183;37699 B09984.202;37764 B09984.184;35729 B09984.217;35829 B09984.185;37698 B09984.203;37763 B09984.186;37699 B09984.212;37764 B09984.187;37818 B09984.204;37838 B09984.188"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08494 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-83945) 16777216, degreeTerms% "08494 1;08499 -1;17723 -1;19297 -1;19304 -1;20917 -1;19311 -2;26387 -2;26397 -2;30714 -2;20922 -1;30723 -1;30729 -1;36992 -1;34702 -1;35090 -1;35098 -1;35828 -1;35112 -2;37453 -2;37463 -2;37765 -2;35842 -1;37776 -1;37783 -1;37839 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08499 B09984.126;17723 B09984.157;19297 B09984.158;19304 B09984.159;20917 B09984.160;19311 B09984.161;26387 B09984.162;26397 B09984.163;30714 B09984.164;19311 B09984.165;26387 B09984.166;26397 B09984.167;30714 B09984.168;20922 B09984.169;30723 B09984.170;30729 B09984.171;36992 B09984.172;34702 B09984.173;35090 B09984.174;35098 B09984.175;35828 B09984.176;35112 B09984.177;37453 B09984.178;37463 B09984.179;37765 B09984.180;35112 B09984.181;37453 B09984.182;37463 B09984.183;37765 B09984.184;35842 B09984.185;37776 B09984.186;37783 B09984.187;37839 B09984.188"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08494 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-121815) 33554432, degreeTerms% "08494 1;08498 -1;18889 -1;19297 -1;20860 -1;20917 -1;25924 -2;26387 -2;30589 -2;30714 -2;30599 -1;30723 -1;36967 -1;36992 -1;34963 -1;35090 -1;35728 -1;35828 -1;37398 -2;37453 -2;37700 -2;37765 -2;37711 -1;37776 -1;37819 -1;37839 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08498 B09984.126;18889 B09984.189;19297 B09984.158;20860 B09984.190;20917 B09984.160;25924 B09984.191;26387 B09984.162;30589 B09984.192;30714 B09984.164;25924 B09984.193;26387 B09984.166;30589 B09984.194;30714 B09984.168;30599 B09984.195;30723 B09984.170;36967 B09984.196;36992 B09984.172;34963 B09984.197;35090 B09984.174;35728 B09984.198;35828 B09984.176;37398 B09984.199;37453 B09984.178;37700 B09984.200;37765 B09984.180;37398 B09984.201;37453 B09984.182;37700 B09984.202;37765 B09984.184;37711 B09984.203;37776 B09984.186;37819 B09984.204;37839 B09984.188"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08494 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-13415) 8388608, degreeTerms% "08494 1;08497 -1;18895 -1;19304 -1;20860 -1;20917 -1;25933 -2;26397 -2;30589 -2;30714 -2;30605 -1;30729 -1;36967 -1;36992 -1;34970 -1;35098 -1;35728 -1;35828 -1;37408 -2;37463 -2;37700 -2;37765 -2;37718 -1;37783 -1;37819 -1;37839 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08497 B09984.126;18895 B09984.205;19304 B09984.159;20860 B09984.190;20917 B09984.160;25933 B09984.206;26397 B09984.163;30589 B09984.192;30714 B09984.164;25933 B09984.207;26397 B09984.167;30589 B09984.194;30714 B09984.168;30605 B09984.208;30729 B09984.171;36967 B09984.196;36992 B09984.172;34970 B09984.209;35098 B09984.175;35728 B09984.198;35828 B09984.176;37408 B09984.210;37463 B09984.179;37700 B09984.200;37765 B09984.180;37408 B09984.211;37463 B09984.183;37700 B09984.202;37765 B09984.184;37718 B09984.212;37783 B09984.187;37819 B09984.204;37839 B09984.188"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08494 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (124379) 33554432, degreeTerms% "08494 1;08496 -1;18901 -1;19311 -1;25924 -1;26387 -1;25933 -1;26397 -1;30589 -1;30714 -1;20867 -1;20922 -1;30599 -1;30723 -1;30605 -1;30729 -1;36967 -1;36992 -1;34977 -1;35112 -1;37398 -1;37453 -1;37408 -1;37463 -1;37700 -1;37765 -1;35736 -1;35842 -1;37711 -1;37776 -1;37718 -1;37783 -1;37819 -1;37839 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08496 B09984.213;18901 B09984.214;19311 B09984.161;25924 B09984.191;26387 B09984.162;25933 B09984.206;26397 B09984.163;30589 B09984.192;30714 B09984.164;20867 B09984.215;20922 B09984.169;30599 B09984.195;30723 B09984.170;30605 B09984.208;30729 B09984.171;36967 B09984.196;36992 B09984.172;34977 B09984.216;35112 B09984.177;37398 B09984.199;37453 B09984.178;37408 B09984.210;37463 B09984.179;37700 B09984.200;37765 B09984.180;35736 B09984.217;35842 B09984.185;37711 B09984.203;37776 B09984.186;37718 B09984.212;37783 B09984.187;37819 B09984.204;37839 B09984.188"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (124379) 33554432, degreeTerms% "08494 1;08496 -1;18901 -1;19311 -1;25924 -1;26387 -1;25933 -1;26397 -1;30589 -1;30714 -1;20867 -1;20922 -1;30599 -1;30723 -1;30605 -1;30729 -1;36967 -1;36992 -1;34977 -1;35112 -1;37398 -1;37453 -1;37408 -1;37463 -1;37700 -1;37765 -1;35736 -1;35842 -1;37711 -1;37776 -1;37718 -1;37783 -1;37819 -1;37839 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08494 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-682293) 33554432, degreeTerms% "08494 1;08495 -1;34687 -1;34702 -1;34963 -1;35090 -1;34970 -1;35098 -1;35728 -1;35828 -1;34977 -2;35112 -2;37398 -2;37453 -2;37408 -2;37463 -2;37700 -2;37765 -2;35736 -1;35842 -1;37711 -1;37776 -1;37718 -1;37783 -1;37819 -1;37839 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08495 B09984.126;34687 B09984.218;34702 B09984.173;34963 B09984.197;35090 B09984.174;34970 B09984.209;35098 B09984.175;35728 B09984.198;35828 B09984.176;34977 B09984.216;35112 B09984.177;37398 B09984.199;37453 B09984.178;37408 B09984.210;37463 B09984.179;37700 B09984.200;37765 B09984.180;34977 B09984.219;35112 B09984.181;37398 B09984.201;37453 B09984.182;37408 B09984.211;37463 B09984.183;37700 B09984.202;37765 B09984.184;35736 B09984.217;35842 B09984.185;37711 B09984.203;37776 B09984.186;37718 B09984.212;37783 B09984.187;37819 B09984.204;37839 B09984.188"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03576 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1594621) 67108864, degreeTerms% "03576 1;03581 -1;08506 -1;11287 -1;11339 -1;11852 -1;11366 -1;14919 -1;15001 -1;15539 -1;11387 -1;14926 -1;15015 -1;15545 -1;11874 -1;15588 -1;15626 -1;15867 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03581 B09984.125;08506 B09984.126;11287 B09984.127;11339 B09984.128;11852 B09984.129;11366 B09984.130;14919 B09984.131;15001 B09984.132;15539 B09984.133;11387 B09984.134;14926 B09984.135;15015 B09984.136;15545 B09984.137;11874 B09984.138;15588 B09984.139;15626 B09984.140;15867 B09984.141"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03576 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-762205) 67108864, degreeTerms% "03576 1;03580 -1;09189 -1;11287 -1;11491 -1;11852 -1;13632 -1;14919 -1;15135 -1;15539 -1;13672 -1;14926 -1;15149 -1;15545 -1;15179 -1;15588 -1;15809 -1;15867 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03580 B09984.125;09189 B09984.142;11287 B09984.127;11491 B09984.143;11852 B09984.129;13632 B09984.144;14919 B09984.131;15135 B09984.232;15539 B09984.133;13672 B09984.146;14926 B09984.135;15149 B09984.147;15545 B09984.137;15179 B09984.148;15588 B09984.139;15809 B09984.233;15867 B09984.141"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03576 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1201289) 67108864, degreeTerms% "03576 1;03579 -1;09316 -1;11339 -1;11491 -1;11852 -1;13759 -1;15001 -1;15135 -1;15539 -1;13818 -1;15015 -1;15149 -1;15545 -1;15236 -1;15626 -1;15809 -1;15867 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03579 B09984.125;09316 B09984.150;11339 B09984.128;11491 B09984.143;11852 B09984.129;13759 B09984.226;15001 B09984.132;15135 B09984.232;15539 B09984.133;13818 B09984.152;15015 B09984.136;15149 B09984.147;15545 B09984.137;15236 B09984.234;15626 B09984.140;15809 B09984.233;15867 B09984.141"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03576 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-433717) 33554432, degreeTerms% "03576 1;03578 -1;09249 -1;11366 -1;13632 -1;14919 -1;13759 -1;15001 -1;15135 -1;15539 -1;11567 -1;11874 -1;15179 -1;15588 -1;15236 -1;15626 -1;15809 -1;15867 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03578 B09984.125;09249 B09984.155;11366 B09984.130;13632 B09984.144;14919 B09984.131;13759 B09984.226;15001 B09984.132;15135 B09984.232;15539 B09984.133;11567 B09984.156;11874 B09984.138;15179 B09984.148;15588 B09984.139;15236 B09984.234;15626 B09984.140;15809 B09984.233;15867 B09984.141"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03576 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1513185) 67108864, degreeTerms% "03576 1;03577 -1;09336 -1;11387 -1;13672 -1;14926 -1;13818 -1;15015 -1;15149 -1;15545 -1;11567 -1;11874 -1;15179 -1;15588 -1;15236 -1;15626 -1;15809 -1;15867 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03577 B09984.125;09336 B09984.235;11387 B09984.134;13672 B09984.146;14926 B09984.135;13818 B09984.152;15015 B09984.136;15149 B09984.147;15545 B09984.137;11567 B09984.156;11874 B09984.138;15179 B09984.148;15588 B09984.139;15236 B09984.234;15626 B09984.140;15809 B09984.233;15867 B09984.141"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08500 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-286111) 33554432, degreeTerms% "08500 1;08506 -1;17724 -1;19298 -1;19307 -1;20918 -1;19312 -1;26388 -1;26401 -1;30715 -1;19315 -1;26389 -1;26403 -1;30716 -1;20923 -1;30724 -1;30731 -1;36996 -1;34704 -1;35093 -1;35102 -1;35831 -1;35120 -1;37457 -1;37469 -1;37770 -1;35122 -1;37458 -1;37470 -1;37771 -1;35849 -1;37780 -1;37788 -1;37844 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08506 B09984.126;17724 B09984.157;19298 B09984.158;19307 B09984.159;20918 B09984.160;19312 B09984.161;26388 B09984.162;26401 B09984.163;30715 B09984.164;19315 B09984.165;26389 B09984.166;26403 B09984.167;30716 B09984.168;20923 B09984.169;30724 B09984.170;30731 B09984.171;36996 B09984.172;34704 B09984.173;35093 B09984.174;35102 B09984.175;35831 B09984.176;35120 B09984.177;37457 B09984.178;37469 B09984.179;37770 B09984.180;35122 B09984.181;37458 B09984.182;37470 B09984.183;37771 B09984.184;35849 B09984.185;37780 B09984.186;37788 B09984.187;37844 B09984.188"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1759, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08500 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (1005173) 67108864, degreeTerms% "08500 1;08505 -1;18890 -1;19298 -1;20861 -1;20918 -1;25925 -1;26388 -1;30590 -1;30715 -1;25926 -1;26389 -1;30592 -1;30716 -1;30600 -1;30724 -1;36971 -1;36996 -1;34966 -1;35093 -1;35731 -1;35831 -1;37402 -1;37457 -1;37705 -1;37770 -1;37403 -1;37458 -1;37706 -1;37771 -1;37715 -1;37780 -1;37824 -1;37844 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08505 B09984.126;18890 B09984.189;19298 B09984.158;20861 B09984.190;20918 B09984.160;25925 B09984.191;26388 B09984.162;30590 B09984.192;30715 B09984.164;25926 B09984.193;26389 B09984.166;30592 B09984.194;30716 B09984.168;30600 B09984.195;30724 B09984.170;36971 B09984.196;36996 B09984.172;34966 B09984.197;35093 B09984.174;35731 B09984.198;35831 B09984.176;37402 B09984.199;37457 B09984.178;37705 B09984.200;37770 B09984.180;37403 B09984.201;37458 B09984.182;37706 B09984.202;37771 B09984.184;37715 B09984.203;37780 B09984.186;37824 B09984.204;37844 B09984.188"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01759.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows10096
end
