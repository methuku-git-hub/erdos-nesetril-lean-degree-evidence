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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows10368
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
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
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P042
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P057
public import ENReplay.Keys.P060
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01781
public import ENReplay.Keys.P038
public import ENReplay.Keys.P055
public import ENReplay.Keys.P061
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows10368

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00635 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3072649) 33554432, degreeTerms% "00635 1;00636 -1;02271 -1;03010 -2;03483 -1;03117 -1;03567 -2;03731 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00636 B10368.0;02271 B10368.1;03010 B10368.2;03010 B10368.3;03483 B10368.4;03117 B10368.5;03567 B10368.6;03567 B10368.7;03731 B10368.8"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00635 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-7304063) 67108864, degreeTerms% "00635 1;00639 -1;02052 -1;02864 -2;03394 -1;03117 -1;03567 -2;03731 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00639 B10368.0;02052 B10368.9;02864 B10368.10;02864 B10368.11;03394 B10368.12;03117 B10368.5;03567 B10368.6;03567 B10368.7;03731 B10368.8"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02261 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-6520831) 67108864, degreeTerms% "02261 1;02262 -1;08655 -1;09964 -2;11056 -1;12441 -1;12719 -2;13451 -1;12757 -1;13612 -2;14046 -1;13012 -1;13815 -2;14322 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02262 B10368.13;08655 B10368.14;12441 B10368.15;09964 B10368.16;12719 B10368.17;09964 B10368.18;12719 B10368.19;11056 B10368.20;13451 B10368.21;12757 B10368.22;13012 B10368.23;13612 B10368.24;13815 B10368.25;13612 B10368.26;13815 B10368.27;14046 B10368.28;14322 B10368.29"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02261 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-725569) 33554432, degreeTerms% "02261 1;02267 -1;05334 -1;09964 -1;07544 -1;11056 -1;06628 -1;12719 -1;09083 -1;13451 -1;08825 -1;13612 -1;12115 -1;14046 -1;09312 -1;13815 -1;12230 -1;14322 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02267 B10368.30;05334 B10368.31;06628 B10368.32;07544 B10368.33;09083 B10368.34;08825 B10368.35;09312 B10368.36;12115 B10368.37;12230 B10368.38;09964 B10368.16;12719 B10368.17;11056 B10368.20;13451 B10368.21;13612 B10368.24;13815 B10368.25;14046 B10368.28;14322 B10368.29"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-725569) 33554432, degreeTerms% "02261 1;02267 -1;05334 -1;09964 -1;07544 -1;11056 -1;06628 -1;12719 -1;09083 -1;13451 -1;08825 -1;13612 -1;12115 -1;14046 -1;09312 -1;13815 -1;12230 -1;14322 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02261 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (307125) 33554432, degreeTerms% "02261 1;02272 -1;04638 -1;12441 -1;06628 -2;12719 -2;09083 -1;13451 -1;06774 -1;13012 -1;09312 -2;13815 -2;12230 -1;14322 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02272 B10368.13;04638 B10368.39;06628 B10368.32;06628 B10368.40;09083 B10368.34;06774 B10368.41;09312 B10368.36;09312 B10368.42;12230 B10368.38;12441 B10368.15;12719 B10368.17;12719 B10368.19;13451 B10368.21;13012 B10368.23;13815 B10368.25;13815 B10368.27;14322 B10368.29"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02261 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (120153) 33554432, degreeTerms% "02261 1;02264 -1;05830 -1;12757 -1;08825 -2;13612 -2;12115 -1;14046 -1;06774 -1;13012 -1;09312 -2;13815 -2;12230 -1;14322 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02264 B10368.13;05830 B10368.43;06774 B10368.41;08825 B10368.35;09312 B10368.36;08825 B10368.44;09312 B10368.42;12115 B10368.37;12230 B10368.38;12757 B10368.22;13012 B10368.23;13612 B10368.24;13815 B10368.25;13612 B10368.26;13815 B10368.27;14046 B10368.28;14322 B10368.29"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08650 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3828947) 33554432, degreeTerms% "08650 1;08655 -1;17785 -1;19543 -2;20952 -1;22708 -1;26765 -2;30773 -1;22904 -1;27002 -2;31010 -1;30450 -1;36809 -2;37923 -1;32046 -1;32184 -2;33146 -1;38144 -1;38172 -2;38232 -1;38254 -1;38349 -2;38445 -1;38493 -1;38606 -2;38721 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08655 B10368.45;17785 B10368.46;19543 B10368.47;19543 B10368.48;20952 B10368.49;22708 B10368.50;26765 B10368.51;26765 B10368.52;30773 B10368.53;22904 B10368.54;27002 B10368.55;27002 B10368.56;31010 B10368.57;30450 B10368.58;36809 B10368.59;36809 B10368.60;37923 B10368.61;32046 B10368.62;32184 B10368.63;32184 B10368.64;33146 B10368.65;38144 B10368.66;38172 B10368.67;38172 B10368.68;38232 B10368.69;38254 B10368.70;38349 B10368.71;38349 B10368.72;38445 B10368.73;38493 B10368.74;38606 B10368.75;38606 B10368.76;38721 B10368.77"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08650 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (21395) 16777216, degreeTerms% "08650 1;08654 -1;18139 -1;19543 -1;20026 -1;20952 -1;24734 -1;26765 -1;28125 -1;30773 -1;26518 -1;27002 -1;30883 -1;31010 -1;34739 -1;36809 -1;37872 -1;37923 -1;27532 -1;32184 -1;29692 -1;33146 -1;32261 -1;38172 -1;37026 -1;38232 -1;38285 -1;38349 -1;38394 -1;38445 -1;38530 -1;38606 -1;38660 -1;38721 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08654 B10368.78;18139 B10368.79;19543 B10368.47;20026 B10368.80;20952 B10368.49;24734 B10368.81;26765 B10368.51;28125 B10368.82;30773 B10368.53;26518 B10368.83;27002 B10368.55;30883 B10368.84;31010 B10368.57;34739 B10368.85;36809 B10368.59;37872 B10368.86;37923 B10368.61;27532 B10368.87;32184 B10368.63;29692 B10368.88;33146 B10368.65;32261 B10368.89;38172 B10368.67;37026 B10368.90;38232 B10368.69;38285 B10368.91;38349 B10368.71;38394 B10368.92;38445 B10368.73;38530 B10368.93;38606 B10368.75;38660 B10368.94;38721 B10368.77"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (21395) 16777216, degreeTerms% "08650 1;08654 -1;18139 -1;19543 -1;20026 -1;20952 -1;24734 -1;26765 -1;28125 -1;30773 -1;26518 -1;27002 -1;30883 -1;31010 -1;34739 -1;36809 -1;37872 -1;37923 -1;27532 -1;32184 -1;29692 -1;33146 -1;32261 -1;38172 -1;37026 -1;38232 -1;38285 -1;38349 -1;38394 -1;38445 -1;38530 -1;38606 -1;38660 -1;38721 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08650 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2311553) 33554432, degreeTerms% "08650 1;08653 -1;21666 -1;22708 -1;24734 -2;26765 -2;28125 -1;30773 -1;25076 -1;30450 -1;34739 -2;36809 -2;37872 -1;37923 -1;23546 -1;38144 -1;32261 -2;38172 -2;37026 -1;38232 -1;32364 -1;38493 -1;38530 -2;38606 -2;38660 -1;38721 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08653 B10368.45;21666 B10368.95;22708 B10368.50;24734 B10368.81;26765 B10368.51;24734 B10368.96;26765 B10368.52;28125 B10368.82;30773 B10368.53;25076 B10368.97;30450 B10368.58;34739 B10368.85;36809 B10368.59;34739 B10368.98;36809 B10368.60;37872 B10368.86;37923 B10368.61;23546 B10368.99;38144 B10368.66;32261 B10368.89;38172 B10368.67;32261 B10368.100;38172 B10368.68;37026 B10368.90;38232 B10368.69;32364 B10368.101;38493 B10368.74;38530 B10368.93;38606 B10368.75;38530 B10368.102;38606 B10368.76;38660 B10368.94;38721 B10368.77"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08650 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-6043247) 67108864, degreeTerms% "08650 1;08652 -1;21904 -1;22904 -1;26518 -2;27002 -2;30883 -1;31010 -1;25076 -1;30450 -1;34739 -2;36809 -2;37872 -1;37923 -1;31300 -1;38254 -1;38285 -2;38349 -2;38394 -1;38445 -1;32364 -1;38493 -1;38530 -2;38606 -2;38660 -1;38721 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08652 B10368.45;21904 B10368.103;22904 B10368.54;26518 B10368.83;27002 B10368.55;26518 B10368.104;27002 B10368.56;30883 B10368.84;31010 B10368.57;25076 B10368.97;30450 B10368.58;34739 B10368.85;36809 B10368.59;34739 B10368.98;36809 B10368.60;37872 B10368.86;37923 B10368.61;31300 B10368.105;38254 B10368.70;38285 B10368.91;38349 B10368.71;38285 B10368.106;38349 B10368.72;38394 B10368.92;38445 B10368.73;32364 B10368.101;38493 B10368.74;38530 B10368.93;38606 B10368.75;38530 B10368.102;38606 B10368.76;38660 B10368.94;38721 B10368.77"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1780, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08650 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-131511) 16777216, degreeTerms% "08650 1;08651 -1;22677 -1;32046 -1;27532 -2;32184 -2;29692 -1;33146 -1;23546 -1;38144 -1;32261 -2;38172 -2;37026 -1;38232 -1;31300 -1;38254 -1;38285 -2;38349 -2;38394 -1;38445 -1;32364 -1;38493 -1;38530 -2;38606 -2;38660 -1;38721 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08651 B10368.45;22677 B10368.107;32046 B10368.62;27532 B10368.87;32184 B10368.63;27532 B10368.108;32184 B10368.64;29692 B10368.88;33146 B10368.65;23546 B10368.99;38144 B10368.66;32261 B10368.89;38172 B10368.67;32261 B10368.100;38172 B10368.68;37026 B10368.90;38232 B10368.69;31300 B10368.105;38254 B10368.70;38285 B10368.91;38349 B10368.71;38285 B10368.106;38349 B10368.72;38394 B10368.92;38445 B10368.73;32364 B10368.101;38493 B10368.74;38530 B10368.93;38606 B10368.75;38530 B10368.102;38606 B10368.76;38660 B10368.94;38721 B10368.77"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01780.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02927 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-453037) 67108864, degreeTerms% "02927 1;02929 -1;08662 -1;10056 -1;10625 -1;11304 -1;12674 -1;13236 -1;13724 -1;14173 -1;13464 -1;14603 -1;14723 -1;14958 -1;14827 -1;15017 -1;15199 -1;15361 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02929 B10368.109;08662 B10368.110;10056 B10368.111;10625 B10368.112;11304 B10368.113;12674 B10368.114;13236 B10368.115;13724 B10368.116;14173 B10368.117;13464 B10368.118;14603 B10368.119;14723 B10368.120;14958 B10368.121;14827 B10368.122;15017 B10368.123;15199 B10368.124;15361 B10368.125"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02927 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-149059) 8388608, degreeTerms% "02927 1;02941 -1;05743 -1;10056 -1;07951 -1;11304 -1;07983 -1;13236 -1;10827 -1;14173 -1;10140 -1;14603 -1;13289 -1;14958 -1;11396 -1;15017 -1;14210 -1;15361 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02941 B10368.109;05743 B10368.126;07951 B10368.127;07983 B10368.128;10827 B10368.129;10056 B10368.111;11304 B10368.113;13236 B10368.115;14173 B10368.117;10140 B10368.130;13289 B10368.131;11396 B10368.132;14210 B10368.133;14603 B10368.119;14958 B10368.121;15017 B10368.123;15361 B10368.125"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02927 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-791883) 67108864, degreeTerms% "02927 1;02936 -1;06616 -1;10625 -1;07951 -1;11304 -1;10249 -1;13724 -1;10827 -1;14173 -1;12711 -1;14723 -1;13289 -1;14958 -1;13770 -1;15199 -1;14210 -1;15361 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02936 B10368.109;06616 B10368.134;07951 B10368.127;10249 B10368.135;10827 B10368.129;10625 B10368.112;11304 B10368.113;13724 B10368.116;14173 B10368.117;12711 B10368.136;13289 B10368.131;13770 B10368.137;14210 B10368.133;14723 B10368.120;14958 B10368.121;15199 B10368.124;15361 B10368.125"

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

end EN.Certificate.ReplayDegreeRows.Rows10368
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10384

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02927 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-505543) 67108864, degreeTerms% "02927 1;02932 -1;06636 -1;12674 -1;07983 -1;13236 -1;10249 -1;13724 -1;10827 -1;14173 -1;10685 -1;14827 -1;11396 -1;15017 -1;13770 -1;15199 -1;14210 -1;15361 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02932 B10368.109;06636 B10368.138;07983 B10368.128;10249 B10368.135;10827 B10368.129;12674 B10368.114;13236 B10368.115;13724 B10368.116;14173 B10368.117;10685 B10368.139;11396 B10368.132;13770 B10368.137;14210 B10368.133;14827 B10368.122;15017 B10368.123;15199 B10368.124;15361 B10368.125"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02927 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-17623) 1048576, degreeTerms% "02927 1;02928 -1;08868 -1;13464 -1;10140 -1;14603 -1;12711 -1;14723 -1;13289 -1;14958 -1;10685 -1;14827 -1;11396 -1;15017 -1;13770 -1;15199 -1;14210 -1;15361 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02928 B10368.109;08868 B10368.140;10140 B10368.130;12711 B10368.136;13289 B10368.131;10685 B10368.139;11396 B10368.132;13770 B10368.137;14210 B10368.133;13464 B10368.118;14603 B10368.119;14723 B10368.120;14958 B10368.121;14827 B10368.122;15017 B10368.123;15199 B10368.124;15361 B10368.125"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08656 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-341231) 33554432, degreeTerms% "08656 1;08662 -1;17786 -1;19550 -1;19605 -1;20953 -1;22764 -1;26773 -1;26839 -1;30776 -1;22955 -1;27014 -1;27052 -1;31017 -1;30530 -1;36817 -1;36863 -1;37924 -1;32091 -1;32276 -1;32680 -1;33239 -1;38157 -1;38191 -1;38729 -1;38766 -1;38298 -1;38839 -1;38918 -1;39087 -1;39231 -1;39400 -1;39569 -1;39765 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08662 B10368.141;17786 B10368.142;19550 B10368.143;19605 B10368.144;20953 B10368.145;22764 B10368.146;26773 B10368.147;26839 B10368.148;30776 B10368.149;22955 B10368.150;27014 B10368.151;27052 B10368.152;31017 B10368.153;30530 B10368.154;36817 B10368.155;36863 B10368.156;37924 B10368.157;32091 B10368.158;32276 B10368.159;32680 B10368.160;33239 B10368.161;38157 B10368.162;38191 B10368.163;38729 B10368.164;38766 B10368.165;38298 B10368.166;38839 B10368.167;38918 B10368.168;39087 B10368.169;39231 B10368.170;39400 B10368.171;39569 B10368.172;39765 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08656 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-864673) 33554432, degreeTerms% "08656 1;08661 -1;18155 -1;19550 -1;20072 -1;20953 -1;24811 -1;26773 -1;28201 -1;30776 -1;26542 -1;27014 -1;30891 -1;31017 -1;34878 -1;36817 -1;37873 -1;37924 -1;27645 -1;32276 -1;29765 -1;33239 -1;35024 -1;38191 -1;37150 -1;38766 -1;38796 -1;38839 -1;38996 -1;39087 -1;39309 -1;39400 -1;39660 -1;39765 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08661 B10368.141;18155 B10368.174;19550 B10368.143;20072 B10368.175;20953 B10368.145;24811 B10368.176;26773 B10368.147;28201 B10368.177;30776 B10368.149;26542 B10368.178;27014 B10368.151;30891 B10368.179;31017 B10368.153;34878 B10368.180;36817 B10368.155;37873 B10368.181;37924 B10368.157;27645 B10368.182;32276 B10368.159;29765 B10368.183;33239 B10368.161;35024 B10368.184;38191 B10368.163;37150 B10368.185;38766 B10368.165;38796 B10368.186;38839 B10368.167;38996 B10368.187;39087 B10368.169;39309 B10368.188;39400 B10368.171;39660 B10368.189;39765 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08656 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-134973) 8388608, degreeTerms% "08656 1;08660 -1;18542 -1;19605 -1;20072 -1;20953 -1;26428 -1;26839 -1;28201 -1;30776 -1;26718 -1;27052 -1;30891 -1;31017 -1;36779 -1;36863 -1;37873 -1;37924 -1;28512 -1;32680 -1;29765 -1;33239 -1;37061 -1;38729 -1;37150 -1;38766 -1;38875 -1;38918 -1;38996 -1;39087 -1;39478 -1;39569 -1;39660 -1;39765 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08660 B10368.141;18542 B10368.190;19605 B10368.144;20072 B10368.175;20953 B10368.145;26428 B10368.191;26839 B10368.148;28201 B10368.177;30776 B10368.149;26718 B10368.192;27052 B10368.152;30891 B10368.179;31017 B10368.153;36779 B10368.193;36863 B10368.156;37873 B10368.181;37924 B10368.157;28512 B10368.194;32680 B10368.160;29765 B10368.183;33239 B10368.161;37061 B10368.195;38729 B10368.164;37150 B10368.185;38766 B10368.165;38875 B10368.196;38918 B10368.168;38996 B10368.187;39087 B10368.169;39478 B10368.197;39569 B10368.172;39660 B10368.189;39765 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08656 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-522891) 67108864, degreeTerms% "08656 1;08659 -1;21888 -1;22764 -1;24811 -1;26773 -1;26428 -1;26839 -1;28201 -1;30776 -1;28184 -1;30530 -1;34878 -1;36817 -1;36779 -1;36863 -1;37873 -1;37924 -1;32262 -1;38157 -1;35024 -1;38191 -1;37061 -1;38729 -1;37150 -1;38766 -1;39153 -1;39231 -1;39309 -1;39400 -1;39478 -1;39569 -1;39660 -1;39765 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08659 B10368.141;21888 B10368.198;22764 B10368.146;24811 B10368.176;26773 B10368.147;26428 B10368.191;26839 B10368.148;28201 B10368.177;30776 B10368.149;28184 B10368.199;30530 B10368.154;34878 B10368.180;36817 B10368.155;36779 B10368.193;36863 B10368.156;37873 B10368.181;37924 B10368.157;32262 B10368.200;38157 B10368.162;35024 B10368.184;38191 B10368.163;37061 B10368.195;38729 B10368.164;37150 B10368.185;38766 B10368.165;39153 B10368.201;39231 B10368.170;39309 B10368.188;39400 B10368.171;39478 B10368.197;39569 B10368.172;39660 B10368.189;39765 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08656 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-348357) 67108864, degreeTerms% "08656 1;08658 -1;22522 -1;22955 -1;26542 -1;27014 -1;26718 -1;27052 -1;30891 -1;31017 -1;28184 -1;30530 -1;34878 -1;36817 -1;36779 -1;36863 -1;37873 -1;37924 -1;38256 -1;38298 -1;38796 -1;38839 -1;38875 -1;38918 -1;38996 -1;39087 -1;39153 -1;39231 -1;39309 -1;39400 -1;39478 -1;39569 -1;39660 -1;39765 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08658 B10368.141;22522 B10368.202;22955 B10368.150;26542 B10368.178;27014 B10368.151;26718 B10368.192;27052 B10368.152;30891 B10368.179;31017 B10368.153;28184 B10368.199;30530 B10368.154;34878 B10368.180;36817 B10368.155;36779 B10368.193;36863 B10368.156;37873 B10368.181;37924 B10368.157;38256 B10368.203;38298 B10368.166;38796 B10368.186;38839 B10368.167;38875 B10368.196;38918 B10368.168;38996 B10368.187;39087 B10368.169;39153 B10368.201;39231 B10368.170;39309 B10368.188;39400 B10368.171;39478 B10368.197;39569 B10368.172;39660 B10368.189;39765 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08656 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-283911) 67108864, degreeTerms% "08656 1;08657 -1;26527 -1;32091 -1;27645 -1;32276 -1;28512 -1;32680 -1;29765 -1;33239 -1;32262 -1;38157 -1;35024 -1;38191 -1;37061 -1;38729 -1;37150 -1;38766 -1;38256 -1;38298 -1;38796 -1;38839 -1;38875 -1;38918 -1;38996 -1;39087 -1;39153 -1;39231 -1;39309 -1;39400 -1;39478 -1;39569 -1;39660 -1;39765 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08657 B10368.141;26527 B10368.204;32091 B10368.158;27645 B10368.182;32276 B10368.159;28512 B10368.194;32680 B10368.160;29765 B10368.183;33239 B10368.161;32262 B10368.200;38157 B10368.162;35024 B10368.184;38191 B10368.163;37061 B10368.195;38729 B10368.164;37150 B10368.185;38766 B10368.165;38256 B10368.203;38298 B10368.166;38796 B10368.186;38839 B10368.167;38875 B10368.196;38918 B10368.168;38996 B10368.187;39087 B10368.169;39153 B10368.201;39231 B10368.170;39309 B10368.188;39400 B10368.171;39478 B10368.197;39569 B10368.172;39660 B10368.189;39765 B10368.173"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03003 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-32835) 8388608, degreeTerms% "03003 1;03005 -1;08669 -1;10089 -1;10646 -1;11337 -1;12619 -1;13270 -1;13757 -1;14204 -1;13471 -1;14620 -1;14776 -1;15012 -1;14796 -1;15034 -1;15235 -1;15397 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03005 B10368.109;08669 B10368.110;10089 B10368.111;10646 B10368.112;11337 B10368.113;12619 B10368.205;13270 B10368.115;13757 B10368.116;14204 B10368.117;13471 B10368.118;14620 B10368.119;14776 B10368.120;15012 B10368.121;14796 B10368.206;15034 B10368.123;15235 B10368.124;15397 B10368.125"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03003 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (48795) 67108864, degreeTerms% "03003 1;03017 -1;05776 -1;10089 -1;07977 -1;11337 -1;08003 -1;13270 -1;10867 -1;14204 -1;10173 -1;14620 -1;13301 -1;15012 -1;11409 -1;15034 -1;14223 -1;15397 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03017 B10368.109;05776 B10368.126;07977 B10368.127;08003 B10368.128;10867 B10368.129;10089 B10368.111;11337 B10368.113;13270 B10368.115;14204 B10368.117;10173 B10368.130;13301 B10368.131;11409 B10368.132;14223 B10368.133;14620 B10368.119;15012 B10368.121;15034 B10368.123;15397 B10368.125"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03003 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-646783) 33554432, degreeTerms% "03003 1;03012 -1;06630 -1;10646 -1;07977 -1;11337 -1;10273 -1;13757 -1;10867 -1;14204 -1;12718 -1;14776 -1;13301 -1;15012 -1;13777 -1;15235 -1;14223 -1;15397 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03012 B10368.109;06630 B10368.134;07977 B10368.127;10273 B10368.135;10867 B10368.129;10646 B10368.112;11337 B10368.113;13757 B10368.116;14204 B10368.117;12718 B10368.136;13301 B10368.131;13777 B10368.137;14223 B10368.133;14776 B10368.120;15012 B10368.121;15235 B10368.124;15397 B10368.125"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03003 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-598709) 67108864, degreeTerms% "03003 1;03008 -1;06538 -1;12619 -1;08003 -1;13270 -1;10273 -1;13757 -1;10867 -1;14204 -1;10601 -1;14796 -1;11409 -1;15034 -1;13777 -1;15235 -1;14223 -1;15397 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03008 B10368.109;06538 B10368.138;08003 B10368.128;10273 B10368.135;10867 B10368.129;12619 B10368.205;13270 B10368.115;13757 B10368.116;14204 B10368.117;10601 B10368.139;11409 B10368.132;13777 B10368.137;14223 B10368.133;14796 B10368.206;15034 B10368.123;15235 B10368.124;15397 B10368.125"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03003 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2927423) 67108864, degreeTerms% "03003 1;03004 -1;08882 -1;13471 -1;10173 -1;14620 -1;12718 -1;14776 -1;13301 -1;15012 -1;10601 -1;14796 -1;11409 -1;15034 -1;13777 -1;15235 -1;14223 -1;15397 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03004 B10368.109;08882 B10368.140;10173 B10368.130;12718 B10368.136;13301 B10368.131;10601 B10368.139;11409 B10368.132;13777 B10368.137;14223 B10368.133;13471 B10368.118;14620 B10368.119;14776 B10368.120;15012 B10368.121;14796 B10368.206;15034 B10368.123;15235 B10368.124;15397 B10368.125"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08663 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-876135) 33554432, degreeTerms% "08663 1;08669 -1;17787 -1;19551 -1;19606 -1;20954 -1;22755 -1;26774 -1;26840 -1;30777 -1;22956 -1;27015 -1;27054 -1;31019 -1;30520 -1;36818 -1;36865 -1;37926 -1;32097 -1;32284 -1;32685 -1;33248 -1;38158 -1;38198 -1;38730 -1;38774 -1;38299 -1;38840 -1;38919 -1;39088 -1;39232 -1;39401 -1;39570 -1;39766 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08669 B10368.141;17787 B10368.142;19551 B10368.143;19606 B10368.144;20954 B10368.145;22755 B10368.146;26774 B10368.147;26840 B10368.148;30777 B10368.149;22956 B10368.150;27015 B10368.207;27054 B10368.152;31019 B10368.153;30520 B10368.154;36818 B10368.155;36865 B10368.156;37926 B10368.157;32097 B10368.158;32284 B10368.159;32685 B10368.160;33248 B10368.161;38158 B10368.208;38198 B10368.163;38730 B10368.209;38774 B10368.165;38299 B10368.166;38840 B10368.167;38919 B10368.168;39088 B10368.169;39232 B10368.170;39401 B10368.171;39570 B10368.172;39766 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08663 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1383649) 67108864, degreeTerms% "08663 1;08668 -1;18160 -1;19551 -1;20077 -1;20954 -1;24815 -1;26774 -1;28208 -1;30777 -1;26543 -1;27015 -1;30892 -1;31019 -1;34880 -1;36818 -1;37874 -1;37926 -1;27653 -1;32284 -1;29773 -1;33248 -1;35027 -1;38198 -1;37158 -1;38774 -1;38797 -1;38840 -1;38997 -1;39088 -1;39310 -1;39401 -1;39661 -1;39766 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08668 B10368.141;18160 B10368.174;19551 B10368.143;20077 B10368.175;20954 B10368.145;24815 B10368.176;26774 B10368.147;28208 B10368.177;30777 B10368.149;26543 B10368.178;27015 B10368.207;30892 B10368.179;31019 B10368.153;34880 B10368.180;36818 B10368.155;37874 B10368.181;37926 B10368.157;27653 B10368.182;32284 B10368.159;29773 B10368.183;33248 B10368.161;35027 B10368.184;38198 B10368.163;37158 B10368.185;38774 B10368.165;38797 B10368.186;38840 B10368.167;38997 B10368.187;39088 B10368.169;39310 B10368.188;39401 B10368.171;39661 B10368.189;39766 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08663 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-221375) 2097152, degreeTerms% "08663 1;08667 -1;18543 -1;19606 -1;20077 -1;20954 -1;26429 -1;26840 -1;28208 -1;30777 -1;26719 -1;27054 -1;30892 -1;31019 -1;36780 -1;36865 -1;37874 -1;37926 -1;28517 -1;32685 -1;29773 -1;33248 -1;37069 -1;38730 -1;37158 -1;38774 -1;38876 -1;38919 -1;38997 -1;39088 -1;39479 -1;39570 -1;39661 -1;39766 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08667 B10368.141;18543 B10368.190;19606 B10368.144;20077 B10368.175;20954 B10368.145;26429 B10368.191;26840 B10368.148;28208 B10368.177;30777 B10368.149;26719 B10368.192;27054 B10368.152;30892 B10368.179;31019 B10368.153;36780 B10368.193;36865 B10368.156;37874 B10368.181;37926 B10368.157;28517 B10368.194;32685 B10368.160;29773 B10368.183;33248 B10368.161;37069 B10368.195;38730 B10368.209;37158 B10368.185;38774 B10368.165;38876 B10368.196;38919 B10368.168;38997 B10368.187;39088 B10368.169;39479 B10368.197;39570 B10368.172;39661 B10368.189;39766 B10368.173"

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

end EN.Certificate.ReplayDegreeRows.Rows10384
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10400

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08663 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-5171149) 67108864, degreeTerms% "08663 1;08666 -1;21862 -1;22755 -1;24815 -1;26774 -1;26429 -1;26840 -1;28208 -1;30777 -1;28142 -1;30520 -1;34880 -1;36818 -1;36780 -1;36865 -1;37874 -1;37926 -1;32235 -1;38158 -1;35027 -1;38198 -1;37069 -1;38730 -1;37158 -1;38774 -1;39154 -1;39232 -1;39310 -1;39401 -1;39479 -1;39570 -1;39661 -1;39766 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08666 B10368.141;21862 B10368.198;22755 B10368.146;24815 B10368.176;26774 B10368.147;26429 B10368.191;26840 B10368.148;28208 B10368.177;30777 B10368.149;28142 B10368.199;30520 B10368.154;34880 B10368.180;36818 B10368.155;36780 B10368.193;36865 B10368.156;37874 B10368.181;37926 B10368.157;32235 B10368.200;38158 B10368.208;35027 B10368.184;38198 B10368.163;37069 B10368.195;38730 B10368.209;37158 B10368.185;38774 B10368.165;39154 B10368.201;39232 B10368.170;39310 B10368.188;39401 B10368.171;39479 B10368.197;39570 B10368.172;39661 B10368.189;39766 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08663 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3219869) 67108864, degreeTerms% "08663 1;08665 -1;22523 -1;22956 -1;26543 -1;27015 -1;26719 -1;27054 -1;30892 -1;31019 -1;28142 -1;30520 -1;34880 -1;36818 -1;36780 -1;36865 -1;37874 -1;37926 -1;38257 -1;38299 -1;38797 -1;38840 -1;38876 -1;38919 -1;38997 -1;39088 -1;39154 -1;39232 -1;39310 -1;39401 -1;39479 -1;39570 -1;39661 -1;39766 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08665 B10368.141;22523 B10368.202;22956 B10368.150;26543 B10368.178;27015 B10368.207;26719 B10368.192;27054 B10368.152;30892 B10368.179;31019 B10368.153;28142 B10368.199;30520 B10368.154;34880 B10368.180;36818 B10368.155;36780 B10368.193;36865 B10368.156;37874 B10368.181;37926 B10368.157;38257 B10368.203;38299 B10368.166;38797 B10368.186;38840 B10368.167;38876 B10368.196;38919 B10368.168;38997 B10368.187;39088 B10368.169;39154 B10368.201;39232 B10368.170;39310 B10368.188;39401 B10368.171;39479 B10368.197;39570 B10368.172;39661 B10368.189;39766 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08663 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-4986905) 67108864, degreeTerms% "08663 1;08664 -1;26531 -1;32097 -1;27653 -1;32284 -1;28517 -1;32685 -1;29773 -1;33248 -1;32235 -1;38158 -1;35027 -1;38198 -1;37069 -1;38730 -1;37158 -1;38774 -1;38257 -1;38299 -1;38797 -1;38840 -1;38876 -1;38919 -1;38997 -1;39088 -1;39154 -1;39232 -1;39310 -1;39401 -1;39479 -1;39570 -1;39661 -1;39766 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08664 B10368.141;26531 B10368.204;32097 B10368.158;27653 B10368.182;32284 B10368.159;28517 B10368.194;32685 B10368.160;29773 B10368.183;33248 B10368.161;32235 B10368.200;38158 B10368.208;35027 B10368.184;38198 B10368.163;37069 B10368.195;38730 B10368.209;37158 B10368.185;38774 B10368.165;38257 B10368.203;38299 B10368.166;38797 B10368.186;38840 B10368.167;38876 B10368.196;38919 B10368.168;38997 B10368.187;39088 B10368.169;39154 B10368.201;39232 B10368.170;39310 B10368.188;39401 B10368.171;39479 B10368.197;39570 B10368.172;39661 B10368.189;39766 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08670 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-812241) 67108864, degreeTerms% "08670 1;08676 -1;17788 -1;19553 -1;19608 -1;20955 -1;22766 -1;26776 -1;26842 -1;30778 -1;22958 -1;27016 -1;27055 -1;31020 -1;30532 -1;36819 -1;36866 -1;37927 -1;32096 -1;32283 -1;32684 -1;33247 -1;38159 -1;38199 -1;38731 -1;38775 -1;38300 -1;38841 -1;38920 -1;39089 -1;39233 -1;39402 -1;39571 -1;39767 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08676 B10368.141;17788 B10368.142;19553 B10368.143;19608 B10368.144;20955 B10368.145;22766 B10368.146;26776 B10368.147;26842 B10368.148;30778 B10368.149;22958 B10368.150;27016 B10368.151;27055 B10368.152;31020 B10368.153;30532 B10368.154;36819 B10368.155;36866 B10368.156;37927 B10368.157;32096 B10368.158;32283 B10368.159;32684 B10368.160;33247 B10368.161;38159 B10368.208;38199 B10368.163;38731 B10368.209;38775 B10368.165;38300 B10368.166;38841 B10368.167;38920 B10368.168;39089 B10368.169;39233 B10368.170;39402 B10368.171;39571 B10368.172;39767 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08670 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2044047) 67108864, degreeTerms% "08670 1;08675 -1;18161 -1;19553 -1;20078 -1;20955 -1;24818 -1;26776 -1;28209 -1;30778 -1;26544 -1;27016 -1;30893 -1;31020 -1;34883 -1;36819 -1;37875 -1;37927 -1;27651 -1;32283 -1;29772 -1;33247 -1;35029 -1;38199 -1;37159 -1;38775 -1;38798 -1;38841 -1;38998 -1;39089 -1;39311 -1;39402 -1;39662 -1;39767 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08675 B10368.141;18161 B10368.174;19553 B10368.143;20078 B10368.175;20955 B10368.145;24818 B10368.176;26776 B10368.147;28209 B10368.177;30778 B10368.149;26544 B10368.178;27016 B10368.151;30893 B10368.179;31020 B10368.153;34883 B10368.180;36819 B10368.155;37875 B10368.181;37927 B10368.157;27651 B10368.182;32283 B10368.159;29772 B10368.183;33247 B10368.161;35029 B10368.184;38199 B10368.163;37159 B10368.185;38775 B10368.165;38798 B10368.186;38841 B10368.167;38998 B10368.187;39089 B10368.169;39311 B10368.188;39402 B10368.171;39662 B10368.189;39767 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08670 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1912655) 67108864, degreeTerms% "08670 1;08674 -1;18544 -1;19608 -1;20078 -1;20955 -1;26430 -1;26842 -1;28209 -1;30778 -1;26720 -1;27055 -1;30893 -1;31020 -1;36781 -1;36866 -1;37875 -1;37927 -1;28515 -1;32684 -1;29772 -1;33247 -1;37070 -1;38731 -1;37159 -1;38775 -1;38877 -1;38920 -1;38998 -1;39089 -1;39480 -1;39571 -1;39662 -1;39767 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08674 B10368.141;18544 B10368.190;19608 B10368.144;20078 B10368.175;20955 B10368.145;26430 B10368.191;26842 B10368.148;28209 B10368.177;30778 B10368.149;26720 B10368.192;27055 B10368.152;30893 B10368.179;31020 B10368.153;36781 B10368.193;36866 B10368.156;37875 B10368.181;37927 B10368.157;28515 B10368.194;32684 B10368.160;29772 B10368.183;33247 B10368.161;37070 B10368.195;38731 B10368.209;37159 B10368.185;38775 B10368.165;38877 B10368.196;38920 B10368.168;38998 B10368.187;39089 B10368.169;39480 B10368.197;39571 B10368.172;39662 B10368.189;39767 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08670 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3049171) 67108864, degreeTerms% "08670 1;08673 -1;21889 -1;22766 -1;24818 -1;26776 -1;26430 -1;26842 -1;28209 -1;30778 -1;28185 -1;30532 -1;34883 -1;36819 -1;36781 -1;36866 -1;37875 -1;37927 -1;32248 -1;38159 -1;35029 -1;38199 -1;37070 -1;38731 -1;37159 -1;38775 -1;39155 -1;39233 -1;39311 -1;39402 -1;39480 -1;39571 -1;39662 -1;39767 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08673 B10368.141;21889 B10368.198;22766 B10368.146;24818 B10368.176;26776 B10368.147;26430 B10368.191;26842 B10368.148;28209 B10368.177;30778 B10368.149;28185 B10368.199;30532 B10368.154;34883 B10368.180;36819 B10368.155;36781 B10368.193;36866 B10368.156;37875 B10368.181;37927 B10368.157;32248 B10368.200;38159 B10368.208;35029 B10368.184;38199 B10368.163;37070 B10368.195;38731 B10368.209;37159 B10368.185;38775 B10368.165;39155 B10368.201;39233 B10368.170;39311 B10368.188;39402 B10368.171;39480 B10368.197;39571 B10368.172;39662 B10368.189;39767 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08670 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-916837) 33554432, degreeTerms% "08670 1;08672 -1;22524 -1;22958 -1;26544 -1;27016 -1;26720 -1;27055 -1;30893 -1;31020 -1;28185 -1;30532 -1;34883 -1;36819 -1;36781 -1;36866 -1;37875 -1;37927 -1;38258 -1;38300 -1;38798 -1;38841 -1;38877 -1;38920 -1;38998 -1;39089 -1;39155 -1;39233 -1;39311 -1;39402 -1;39480 -1;39571 -1;39662 -1;39767 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08672 B10368.141;22524 B10368.202;22958 B10368.150;26544 B10368.178;27016 B10368.151;26720 B10368.192;27055 B10368.152;30893 B10368.179;31020 B10368.153;28185 B10368.199;30532 B10368.154;34883 B10368.180;36819 B10368.155;36781 B10368.193;36866 B10368.156;37875 B10368.181;37927 B10368.157;38258 B10368.203;38300 B10368.166;38798 B10368.186;38841 B10368.167;38877 B10368.196;38920 B10368.168;38998 B10368.187;39089 B10368.169;39155 B10368.201;39233 B10368.170;39311 B10368.188;39402 B10368.171;39480 B10368.197;39571 B10368.172;39662 B10368.189;39767 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08670 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-727239) 16777216, degreeTerms% "08670 1;08671 -1;26501 -1;32096 -1;27651 -1;32283 -1;28515 -1;32684 -1;29772 -1;33247 -1;32248 -1;38159 -1;35029 -1;38199 -1;37070 -1;38731 -1;37159 -1;38775 -1;38258 -1;38300 -1;38798 -1;38841 -1;38877 -1;38920 -1;38998 -1;39089 -1;39155 -1;39233 -1;39311 -1;39402 -1;39480 -1;39571 -1;39662 -1;39767 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08671 B10368.141;26501 B10368.204;32096 B10368.158;27651 B10368.182;32283 B10368.159;28515 B10368.194;32684 B10368.160;29772 B10368.183;33247 B10368.161;32248 B10368.200;38159 B10368.208;35029 B10368.184;38199 B10368.163;37070 B10368.195;38731 B10368.209;37159 B10368.185;38775 B10368.165;38258 B10368.203;38300 B10368.166;38798 B10368.186;38841 B10368.167;38877 B10368.196;38920 B10368.168;38998 B10368.187;39089 B10368.169;39155 B10368.201;39233 B10368.170;39311 B10368.188;39402 B10368.171;39480 B10368.197;39571 B10368.172;39662 B10368.189;39767 B10368.173"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02822 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-417825) 33554432, degreeTerms% "02822 1;02824 -1;08683 -1;10061 -1;10443 -1;11265 -1;12603 -1;13154 -1;13637 -1;14066 -1;13504 -1;14608 -1;14691 -1;14895 -1;14788 -1;14968 -1;15140 -1;15302 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02824 B10368.109;08683 B10368.110;10061 B10368.210;10443 B10368.112;11265 B10368.113;12603 B10368.114;13154 B10368.115;13637 B10368.116;14066 B10368.117;13504 B10368.118;14608 B10368.211;14691 B10368.120;14895 B10368.121;14788 B10368.122;14968 B10368.212;15140 B10368.124;15302 B10368.125"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02822 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-482421) 67108864, degreeTerms% "02822 1;02836 -1;05701 -1;10061 -1;07881 -1;11265 -1;07925 -1;13154 -1;10747 -1;14066 -1;10119 -1;14608 -1;13203 -1;14895 -1;11354 -1;14968 -1;14123 -1;15302 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02836 B10368.109;05701 B10368.126;07881 B10368.127;07925 B10368.128;10747 B10368.129;10061 B10368.210;11265 B10368.113;13154 B10368.115;14066 B10368.117;10119 B10368.130;13203 B10368.131;11354 B10368.132;14123 B10368.133;14608 B10368.211;14895 B10368.121;14968 B10368.212;15302 B10368.125"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02822 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-89365) 4194304, degreeTerms% "02822 1;02831 -1;06441 -1;10443 -1;07881 -1;11265 -1;10228 -1;13637 -1;10747 -1;14066 -1;12658 -1;14691 -1;13203 -1;14895 -1;13676 -1;15140 -1;14123 -1;15302 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02831 B10368.109;06441 B10368.134;07881 B10368.127;10228 B10368.135;10747 B10368.129;10443 B10368.112;11265 B10368.113;13637 B10368.116;14066 B10368.117;12658 B10368.136;13203 B10368.131;13676 B10368.137;14123 B10368.133;14691 B10368.120;14895 B10368.121;15140 B10368.124;15302 B10368.125"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02822 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-740745) 67108864, degreeTerms% "02822 1;02827 -1;06601 -1;12603 -1;07925 -1;13154 -1;10228 -1;13637 -1;10747 -1;14066 -1;10664 -1;14788 -1;11354 -1;14968 -1;13676 -1;15140 -1;14123 -1;15302 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02827 B10368.109;06601 B10368.138;07925 B10368.128;10228 B10368.135;10747 B10368.129;12603 B10368.114;13154 B10368.115;13637 B10368.116;14066 B10368.117;10664 B10368.139;11354 B10368.132;13676 B10368.137;14123 B10368.133;14788 B10368.122;14968 B10368.212;15140 B10368.124;15302 B10368.125"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02822 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-695371) 67108864, degreeTerms% "02822 1;02823 -1;08847 -1;13504 -1;10119 -1;14608 -1;12658 -1;14691 -1;13203 -1;14895 -1;10664 -1;14788 -1;11354 -1;14968 -1;13676 -1;15140 -1;14123 -1;15302 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02823 B10368.109;08847 B10368.140;10119 B10368.130;12658 B10368.136;13203 B10368.131;10664 B10368.139;11354 B10368.132;13676 B10368.137;14123 B10368.133;13504 B10368.118;14608 B10368.211;14691 B10368.120;14895 B10368.121;14788 B10368.122;14968 B10368.212;15140 B10368.124;15302 B10368.125"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08677 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-32951) 33554432, degreeTerms% "08677 1;08683 -1;17789 -1;19554 -1;19609 -1;20956 -1;22770 -1;26777 -1;26843 -1;30779 -1;22962 -1;27017 -1;27056 -1;31021 -1;30539 -1;36821 -1;36867 -1;37929 -1;32083 -1;32266 -1;32646 -1;33228 -1;38147 -1;38183 -1;38723 -1;38749 -1;38303 -1;38845 -1;38924 -1;39090 -1;39234 -1;39403 -1;39572 -1;39768 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08683 B10368.141;17789 B10368.142;19554 B10368.143;19609 B10368.144;20956 B10368.145;22770 B10368.146;26777 B10368.147;26843 B10368.148;30779 B10368.149;22962 B10368.150;27017 B10368.151;27056 B10368.152;31021 B10368.153;30539 B10368.154;36821 B10368.213;36867 B10368.156;37929 B10368.157;32083 B10368.158;32266 B10368.159;32646 B10368.160;33228 B10368.161;38147 B10368.162;38183 B10368.163;38723 B10368.164;38749 B10368.165;38303 B10368.166;38845 B10368.167;38924 B10368.168;39090 B10368.169;39234 B10368.170;39403 B10368.171;39572 B10368.172;39768 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08677 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-182695) 33554432, degreeTerms% "08677 1;08682 -1;18156 -1;19554 -1;20065 -1;20956 -1;24812 -1;26777 -1;28191 -1;30779 -1;26546 -1;27017 -1;30894 -1;31021 -1;34879 -1;36821 -1;37876 -1;37929 -1;27636 -1;32266 -1;29755 -1;33228 -1;35013 -1;38183 -1;37129 -1;38749 -1;38802 -1;38845 -1;38999 -1;39090 -1;39312 -1;39403 -1;39663 -1;39768 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08682 B10368.141;18156 B10368.174;19554 B10368.143;20065 B10368.175;20956 B10368.145;24812 B10368.176;26777 B10368.147;28191 B10368.177;30779 B10368.149;26546 B10368.178;27017 B10368.151;30894 B10368.179;31021 B10368.153;34879 B10368.180;36821 B10368.213;37876 B10368.181;37929 B10368.157;27636 B10368.182;32266 B10368.159;29755 B10368.183;33228 B10368.161;35013 B10368.184;38183 B10368.163;37129 B10368.185;38749 B10368.165;38802 B10368.186;38845 B10368.167;38999 B10368.187;39090 B10368.169;39312 B10368.188;39403 B10368.171;39663 B10368.189;39768 B10368.173"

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

end EN.Certificate.ReplayDegreeRows.Rows10400
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10416

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08677 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (9899) 4194304, degreeTerms% "08677 1;08681 -1;18516 -1;19609 -1;20065 -1;20956 -1;26431 -1;26843 -1;28191 -1;30779 -1;26722 -1;27056 -1;30894 -1;31021 -1;36782 -1;36867 -1;37876 -1;37929 -1;28482 -1;32646 -1;29755 -1;33228 -1;37056 -1;38723 -1;37129 -1;38749 -1;38881 -1;38924 -1;38999 -1;39090 -1;39481 -1;39572 -1;39663 -1;39768 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08681 B10368.141;18516 B10368.190;19609 B10368.144;20065 B10368.175;20956 B10368.145;26431 B10368.191;26843 B10368.148;28191 B10368.177;30779 B10368.149;26722 B10368.192;27056 B10368.152;30894 B10368.179;31021 B10368.153;36782 B10368.193;36867 B10368.156;37876 B10368.181;37929 B10368.157;28482 B10368.194;32646 B10368.160;29755 B10368.183;33228 B10368.161;37056 B10368.195;38723 B10368.164;37129 B10368.185;38749 B10368.165;38881 B10368.196;38924 B10368.168;38999 B10368.187;39090 B10368.169;39481 B10368.197;39572 B10368.172;39663 B10368.189;39768 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08677 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-30719) 4194304, degreeTerms% "08677 1;08680 -1;21890 -1;22770 -1;24812 -1;26777 -1;26431 -1;26843 -1;28191 -1;30779 -1;28186 -1;30539 -1;34879 -1;36821 -1;36782 -1;36867 -1;37876 -1;37929 -1;32257 -1;38147 -1;35013 -1;38183 -1;37056 -1;38723 -1;37129 -1;38749 -1;39156 -1;39234 -1;39312 -1;39403 -1;39481 -1;39572 -1;39663 -1;39768 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08680 B10368.141;21890 B10368.198;22770 B10368.146;24812 B10368.176;26777 B10368.147;26431 B10368.191;26843 B10368.148;28191 B10368.177;30779 B10368.149;28186 B10368.199;30539 B10368.154;34879 B10368.180;36821 B10368.213;36782 B10368.193;36867 B10368.156;37876 B10368.181;37929 B10368.157;32257 B10368.200;38147 B10368.162;35013 B10368.184;38183 B10368.163;37056 B10368.195;38723 B10368.164;37129 B10368.185;38749 B10368.165;39156 B10368.201;39234 B10368.170;39312 B10368.188;39403 B10368.171;39481 B10368.197;39572 B10368.172;39663 B10368.189;39768 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08677 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-317647) 33554432, degreeTerms% "08677 1;08679 -1;22528 -1;22962 -1;26546 -1;27017 -1;26722 -1;27056 -1;30894 -1;31021 -1;28186 -1;30539 -1;34879 -1;36821 -1;36782 -1;36867 -1;37876 -1;37929 -1;38261 -1;38303 -1;38802 -1;38845 -1;38881 -1;38924 -1;38999 -1;39090 -1;39156 -1;39234 -1;39312 -1;39403 -1;39481 -1;39572 -1;39663 -1;39768 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08679 B10368.141;22528 B10368.202;22962 B10368.150;26546 B10368.178;27017 B10368.151;26722 B10368.192;27056 B10368.152;30894 B10368.179;31021 B10368.153;28186 B10368.199;30539 B10368.154;34879 B10368.180;36821 B10368.213;36782 B10368.193;36867 B10368.156;37876 B10368.181;37929 B10368.157;38261 B10368.203;38303 B10368.166;38802 B10368.186;38845 B10368.167;38881 B10368.196;38924 B10368.168;38999 B10368.187;39090 B10368.169;39156 B10368.201;39234 B10368.170;39312 B10368.188;39403 B10368.171;39481 B10368.197;39572 B10368.172;39663 B10368.189;39768 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08677 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1202617) 67108864, degreeTerms% "08677 1;08678 -1;26516 -1;32083 -1;27636 -1;32266 -1;28482 -1;32646 -1;29755 -1;33228 -1;32257 -1;38147 -1;35013 -1;38183 -1;37056 -1;38723 -1;37129 -1;38749 -1;38261 -1;38303 -1;38802 -1;38845 -1;38881 -1;38924 -1;38999 -1;39090 -1;39156 -1;39234 -1;39312 -1;39403 -1;39481 -1;39572 -1;39663 -1;39768 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08678 B10368.141;26516 B10368.204;32083 B10368.158;27636 B10368.182;32266 B10368.159;28482 B10368.194;32646 B10368.160;29755 B10368.183;33228 B10368.161;32257 B10368.200;38147 B10368.162;35013 B10368.184;38183 B10368.163;37056 B10368.195;38723 B10368.164;37129 B10368.185;38749 B10368.165;38261 B10368.203;38303 B10368.166;38802 B10368.186;38845 B10368.167;38881 B10368.196;38924 B10368.168;38999 B10368.187;39090 B10368.169;39156 B10368.201;39234 B10368.170;39312 B10368.188;39403 B10368.171;39481 B10368.197;39572 B10368.172;39663 B10368.189;39768 B10368.173"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02841 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-999307) 67108864, degreeTerms% "02841 1;02842 -1;08690 -1;10068 -1;10632 -1;11311 -1;12653 -1;13198 -1;13670 -1;14117 -1;13511 -1;14612 -1;14730 -1;14964 -1;14703 -1;14907 -1;15146 -1;15308 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02842 B10368.109;08690 B10368.140;10068 B10368.130;12653 B10368.136;13198 B10368.131;10632 B10368.139;11311 B10368.132;13670 B10368.137;14117 B10368.133;13511 B10368.214;14612 B10368.211;14703 B10368.120;14907 B10368.121;14730 B10368.122;14964 B10368.212;15146 B10368.124;15308 B10368.125"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02841 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-211079) 67108864, degreeTerms% "02841 1;02856 -1;05707 -1;10068 -1;07919 -1;11311 -1;07887 -1;13198 -1;10753 -1;14117 -1;10078 -1;14612 -1;13159 -1;14964 -1;11276 -1;14907 -1;14071 -1;15308 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02856 B10368.109;05707 B10368.126;07887 B10368.127;07919 B10368.128;10753 B10368.129;10078 B10368.210;11276 B10368.113;13159 B10368.115;14071 B10368.117;10068 B10368.130;13198 B10368.131;11311 B10368.132;14117 B10368.133;14612 B10368.211;14907 B10368.121;14964 B10368.212;15308 B10368.125"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02841 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-286641) 33554432, degreeTerms% "02841 1;02847 -1;06595 -1;10632 -1;07919 -1;11311 -1;10234 -1;13670 -1;10753 -1;14117 -1;12608 -1;14730 -1;13159 -1;14964 -1;13643 -1;15146 -1;14071 -1;15308 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02847 B10368.109;06595 B10368.138;07919 B10368.128;10234 B10368.135;10753 B10368.129;12608 B10368.114;13159 B10368.115;13643 B10368.116;14071 B10368.117;10632 B10368.139;11311 B10368.132;13670 B10368.137;14117 B10368.133;14730 B10368.122;14964 B10368.212;15146 B10368.124;15308 B10368.125"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02841 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-73677) 67108864, degreeTerms% "02841 1;02851 -1;06447 -1;12653 -1;07887 -1;13198 -1;10234 -1;13670 -1;10753 -1;14117 -1;10454 -1;14703 -1;11276 -1;14907 -1;13643 -1;15146 -1;14071 -1;15308 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02851 B10368.109;06447 B10368.134;07887 B10368.127;10234 B10368.135;10753 B10368.129;10454 B10368.112;11276 B10368.113;13643 B10368.116;14071 B10368.117;12653 B10368.136;13198 B10368.131;13670 B10368.137;14117 B10368.133;14703 B10368.120;14907 B10368.121;15146 B10368.124;15308 B10368.125"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02841 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1001751) 67108864, degreeTerms% "02841 1;02844 -1;08819 -1;13511 -1;10078 -1;14612 -1;12608 -1;14730 -1;13159 -1;14964 -1;10454 -1;14703 -1;11276 -1;14907 -1;13643 -1;15146 -1;14071 -1;15308 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02844 B10368.109;08819 B10368.110;10078 B10368.210;10454 B10368.112;11276 B10368.113;12608 B10368.114;13159 B10368.115;13643 B10368.116;14071 B10368.117;13511 B10368.214;14612 B10368.211;14703 B10368.120;14907 B10368.121;14730 B10368.122;14964 B10368.212;15146 B10368.124;15308 B10368.125"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08684 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1564747) 67108864, degreeTerms% "08684 1;08690 -1;17790 -1;19555 -1;19613 -1;20957 -1;22767 -1;26778 -1;26847 -1;30780 -1;22963 -1;27018 -1;27061 -1;31024 -1;30533 -1;36820 -1;36871 -1;37930 -1;32092 -1;32278 -1;32681 -1;33241 -1;38158 -1;38193 -1;38730 -1;38767 -1;38305 -1;38847 -1;38928 -1;39091 -1;39235 -1;39404 -1;39573 -1;39769 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08690 B10368.141;17790 B10368.142;19555 B10368.143;19613 B10368.144;20957 B10368.145;22767 B10368.146;26778 B10368.147;26847 B10368.148;30780 B10368.149;22963 B10368.150;27018 B10368.207;27061 B10368.152;31024 B10368.153;30533 B10368.154;36820 B10368.155;36871 B10368.156;37930 B10368.157;32092 B10368.158;32278 B10368.159;32681 B10368.160;33241 B10368.161;38158 B10368.162;38193 B10368.163;38730 B10368.164;38767 B10368.165;38305 B10368.166;38847 B10368.167;38928 B10368.168;39091 B10368.169;39235 B10368.170;39404 B10368.171;39573 B10368.172;39769 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08684 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-49261) 8388608, degreeTerms% "08684 1;08689 -1;18157 -1;19555 -1;20073 -1;20957 -1;24802 -1;26778 -1;28202 -1;30780 -1;26547 -1;27018 -1;30896 -1;31024 -1;34865 -1;36820 -1;37877 -1;37930 -1;27646 -1;32278 -1;29767 -1;33241 -1;35006 -1;38193 -1;37151 -1;38767 -1;38804 -1;38847 -1;39000 -1;39091 -1;39313 -1;39404 -1;39664 -1;39769 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08689 B10368.141;18157 B10368.174;19555 B10368.143;20073 B10368.175;20957 B10368.145;24802 B10368.176;26778 B10368.147;28202 B10368.177;30780 B10368.149;26547 B10368.178;27018 B10368.207;30896 B10368.179;31024 B10368.153;34865 B10368.180;36820 B10368.155;37877 B10368.181;37930 B10368.157;27646 B10368.182;32278 B10368.159;29767 B10368.183;33241 B10368.161;35006 B10368.184;38193 B10368.163;37151 B10368.185;38767 B10368.165;38804 B10368.186;38847 B10368.167;39000 B10368.187;39091 B10368.169;39313 B10368.188;39404 B10368.171;39664 B10368.189;39769 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08684 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1149895) 67108864, degreeTerms% "08684 1;08688 -1;18545 -1;19613 -1;20073 -1;20957 -1;26435 -1;26847 -1;28202 -1;30780 -1;26727 -1;27061 -1;30896 -1;31024 -1;36786 -1;36871 -1;37877 -1;37930 -1;28513 -1;32681 -1;29767 -1;33241 -1;37062 -1;38730 -1;37151 -1;38767 -1;38885 -1;38928 -1;39000 -1;39091 -1;39482 -1;39573 -1;39664 -1;39769 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08688 B10368.141;18545 B10368.190;19613 B10368.144;20073 B10368.175;20957 B10368.145;26435 B10368.191;26847 B10368.148;28202 B10368.177;30780 B10368.149;26727 B10368.192;27061 B10368.152;30896 B10368.179;31024 B10368.153;36786 B10368.193;36871 B10368.156;37877 B10368.181;37930 B10368.157;28513 B10368.194;32681 B10368.160;29767 B10368.183;33241 B10368.161;37062 B10368.195;38730 B10368.164;37151 B10368.185;38767 B10368.165;38885 B10368.196;38928 B10368.168;39000 B10368.187;39091 B10368.169;39482 B10368.197;39573 B10368.172;39664 B10368.189;39769 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08684 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-206661) 33554432, degreeTerms% "08684 1;08687 -1;21870 -1;22767 -1;24802 -1;26778 -1;26435 -1;26847 -1;28202 -1;30780 -1;28151 -1;30533 -1;34865 -1;36820 -1;36786 -1;36871 -1;37877 -1;37930 -1;32218 -1;38158 -1;35006 -1;38193 -1;37062 -1;38730 -1;37151 -1;38767 -1;39157 -1;39235 -1;39313 -1;39404 -1;39482 -1;39573 -1;39664 -1;39769 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08687 B10368.141;21870 B10368.198;22767 B10368.146;24802 B10368.176;26778 B10368.147;26435 B10368.191;26847 B10368.148;28202 B10368.177;30780 B10368.149;28151 B10368.199;30533 B10368.154;34865 B10368.180;36820 B10368.155;36786 B10368.193;36871 B10368.156;37877 B10368.181;37930 B10368.157;32218 B10368.200;38158 B10368.162;35006 B10368.184;38193 B10368.163;37062 B10368.195;38730 B10368.164;37151 B10368.185;38767 B10368.165;39157 B10368.201;39235 B10368.170;39313 B10368.188;39404 B10368.171;39482 B10368.197;39573 B10368.172;39664 B10368.189;39769 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08684 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-302221) 33554432, degreeTerms% "08684 1;08686 -1;22529 -1;22963 -1;26547 -1;27018 -1;26727 -1;27061 -1;30896 -1;31024 -1;28151 -1;30533 -1;34865 -1;36820 -1;36786 -1;36871 -1;37877 -1;37930 -1;38263 -1;38305 -1;38804 -1;38847 -1;38885 -1;38928 -1;39000 -1;39091 -1;39157 -1;39235 -1;39313 -1;39404 -1;39482 -1;39573 -1;39664 -1;39769 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08686 B10368.141;22529 B10368.202;22963 B10368.150;26547 B10368.178;27018 B10368.207;26727 B10368.192;27061 B10368.152;30896 B10368.179;31024 B10368.153;28151 B10368.199;30533 B10368.154;34865 B10368.180;36820 B10368.155;36786 B10368.193;36871 B10368.156;37877 B10368.181;37930 B10368.157;38263 B10368.203;38305 B10368.166;38804 B10368.186;38847 B10368.167;38885 B10368.196;38928 B10368.168;39000 B10368.187;39091 B10368.169;39157 B10368.201;39235 B10368.170;39313 B10368.188;39404 B10368.171;39482 B10368.197;39573 B10368.172;39664 B10368.189;39769 B10368.173"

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
  DegreeReuse.fromVerified 4 ⟨1781, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08684 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1644091) 67108864, degreeTerms% "08684 1;08685 -1;26522 -1;32092 -1;27646 -1;32278 -1;28513 -1;32681 -1;29767 -1;33241 -1;32218 -1;38158 -1;35006 -1;38193 -1;37062 -1;38730 -1;37151 -1;38767 -1;38263 -1;38305 -1;38804 -1;38847 -1;38885 -1;38928 -1;39000 -1;39091 -1;39157 -1;39235 -1;39313 -1;39404 -1;39482 -1;39573 -1;39664 -1;39769 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08685 B10368.141;26522 B10368.204;32092 B10368.158;27646 B10368.182;32278 B10368.159;28513 B10368.194;32681 B10368.160;29767 B10368.183;33241 B10368.161;32218 B10368.200;38158 B10368.162;35006 B10368.184;38193 B10368.163;37062 B10368.195;38730 B10368.164;37151 B10368.185;38767 B10368.165;38263 B10368.203;38305 B10368.166;38804 B10368.186;38847 B10368.167;38885 B10368.196;38928 B10368.168;39000 B10368.187;39091 B10368.169;39157 B10368.201;39235 B10368.170;39313 B10368.188;39404 B10368.171;39482 B10368.197;39573 B10368.172;39664 B10368.189;39769 B10368.173"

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
  DegreeReuse.fromVerified 3 ⟨223, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02946 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-91009) 8388608, degreeTerms% "02946 1;02947 -1;08697 -1;10075 -1;10639 -1;11317 -1;12681 -1;13249 -1;13731 -1;14179 -1;13483 -1;14608 -1;14737 -1;14970 -1;14735 -1;14968 -1;15205 -1;15367 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02947 B10368.109;08697 B10368.140;10075 B10368.130;12681 B10368.136;13249 B10368.131;10639 B10368.139;11317 B10368.132;13731 B10368.137;14179 B10368.133;13483 B10368.118;14608 B10368.119;14735 B10368.120;14968 B10368.121;14737 B10368.122;14970 B10368.123;15205 B10368.124;15367 B10368.125"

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

end EN.Certificate.ReplayDegreeRows.Rows10416
end
