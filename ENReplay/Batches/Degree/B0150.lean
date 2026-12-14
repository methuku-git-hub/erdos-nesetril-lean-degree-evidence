module

meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayDegreeMaskMoves.Rows09600
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956
public import ENReplay.Keys.P016
public import ENReplay.Keys.P031
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P041
public import ENReplay.Keys.P043
public import ENReplay.Keys.P050
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P006
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P042
public import ENReplay.Keys.P044
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P049
public import ENReplay.Keys.P051
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P061

@[expose] public section

/- ENReplay.Batches.Degree.B0150 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows09600

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08147 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-550055) 67108864, degreeTerms% "08147 1;08150 -1;20388 -1;20602 -1;20605 -1;20782 -1;23934 -1;24056 -1;24058 -1;24115 -1;29944 -1;30148 -1;30152 -1;30268 -1;34424 -1;34524 -1;34527 -1;34638 -1;29946 -1;30150 -1;30154 -1;30269 -1;34425 -1;34525 -1;34528 -1;34639 -1;36419 -1;36519 -1;36522 -1;36633 -1;36694 -1;36727 -1;36729 -1;36762 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08150 B09600.0;20388 B09600.1;20602 B09600.2;20605 B09600.3;20782 B09600.4;23934 B09600.5;24056 B09600.6;24058 B09600.7;24115 B09600.8;29944 B09600.9;30148 B09600.10;30152 B09600.11;30268 B09600.12;34424 B09600.13;34524 B09600.14;34527 B09600.15;34638 B09600.16;29946 B09600.17;30150 B09600.18;30154 B09600.19;30269 B09600.20;34425 B09600.21;34525 B09600.22;34528 B09600.23;34639 B09600.24;36419 B09600.25;36519 B09600.26;36522 B09600.27;36633 B09600.28;36694 B09600.29;36727 B09600.30;36729 B09600.31;36762 B09600.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08147 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-123849) 67108864, degreeTerms% "08147 1;08149 -1;25334 -1;25529 -1;25533 -1;25602 -1;29944 -2;30148 -2;30152 -2;30268 -2;34424 -1;34524 -1;34527 -1;34638 -1;35476 -1;35538 -1;35540 -1;35610 -1;36419 -2;36519 -2;36522 -2;36633 -2;36694 -1;36727 -1;36729 -1;36762 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08149 B09600.33;25334 B09600.34;25529 B09600.35;25533 B09600.36;25602 B09600.37;29944 B09600.9;30148 B09600.10;30152 B09600.11;30268 B09600.12;29944 B09600.38;30148 B09600.39;30152 B09600.40;30268 B09600.41;34424 B09600.13;34524 B09600.14;34527 B09600.15;34638 B09600.16;35476 B09600.42;35538 B09600.43;35540 B09600.44;35610 B09600.45;36419 B09600.25;36519 B09600.26;36522 B09600.27;36633 B09600.28;36419 B09600.46;36519 B09600.47;36522 B09600.48;36633 B09600.49;36694 B09600.29;36727 B09600.30;36729 B09600.31;36762 B09600.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08147 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-413845) 67108864, degreeTerms% "08147 1;08148 -1;25336 -1;25532 -1;25535 -1;25603 -1;29946 -2;30150 -2;30154 -2;30269 -2;34425 -1;34525 -1;34528 -1;34639 -1;35476 -1;35538 -1;35540 -1;35610 -1;36419 -2;36519 -2;36522 -2;36633 -2;36694 -1;36727 -1;36729 -1;36762 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08148 B09600.33;25336 B09600.50;25532 B09600.51;25535 B09600.52;25603 B09600.53;29946 B09600.17;30150 B09600.18;30154 B09600.19;30269 B09600.20;29946 B09600.54;30150 B09600.55;30154 B09600.56;30269 B09600.57;34425 B09600.21;34525 B09600.22;34528 B09600.23;34639 B09600.24;35476 B09600.42;35538 B09600.43;35540 B09600.44;35610 B09600.45;36419 B09600.25;36519 B09600.26;36522 B09600.27;36633 B09600.28;36419 B09600.46;36519 B09600.47;36522 B09600.48;36633 B09600.49;36694 B09600.29;36727 B09600.30;36729 B09600.31;36762 B09600.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08153 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-13613) 33554432, degreeTerms% "08153 1;08156 -1;17424 -1;17639 -1;20606 -2;20783 -2;24059 -1;24116 -1;25537 -2;25604 -2;30156 -4;30271 -4;34531 -2;34642 -2;35542 -1;35612 -1;36525 -2;36636 -2;36732 -1;36765 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08156 B09600.58;17424 B09600.59;17639 B09600.60;20606 B09600.2;20783 B09600.4;20606 B09600.61;20783 B09600.62;24059 B09600.6;24116 B09600.8;25537 B09600.35;25604 B09600.63;30156 B09600.10;30271 B09600.12;30156 B09600.39;30271 B09600.41;34531 B09600.14;34642 B09600.16;25537 B09600.51;25604 B09600.64;30156 B09600.18;30271 B09600.20;30156 B09600.55;30271 B09600.57;34531 B09600.22;34642 B09600.24;35542 B09600.43;35612 B09600.45;36525 B09600.26;36636 B09600.28;36525 B09600.47;36636 B09600.49;36732 B09600.30;36765 B09600.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-13613) 33554432, degreeTerms% "08153 1;08156 -1;17424 -1;17639 -1;20606 -2;20783 -2;24059 -1;24116 -1;25537 -2;25604 -2;30156 -4;30271 -4;34531 -2;34642 -2;35542 -1;35612 -1;36525 -2;36636 -2;36732 -1;36765 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08153 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-86101) 8388608, degreeTerms% "08153 1;08155 -1;20389 -1;20606 -2;20783 -1;23935 -1;24059 -2;24116 -1;29948 -2;30156 -4;30271 -2;34428 -2;34531 -4;34642 -2;36422 -1;36525 -2;36636 -1;36697 -1;36732 -2;36765 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08155 B09600.0;20389 B09600.1;20606 B09600.2;20606 B09600.3;20783 B09600.4;23935 B09600.5;24059 B09600.6;24059 B09600.7;24116 B09600.8;29948 B09600.9;30156 B09600.10;30156 B09600.11;30271 B09600.12;34428 B09600.13;34531 B09600.14;34531 B09600.15;34642 B09600.16;29948 B09600.17;30156 B09600.18;30156 B09600.19;30271 B09600.20;34428 B09600.21;34531 B09600.22;34531 B09600.23;34642 B09600.24;36422 B09600.25;36525 B09600.26;36525 B09600.27;36636 B09600.28;36697 B09600.29;36732 B09600.30;36732 B09600.31;36765 B09600.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-86101) 8388608, degreeTerms% "08153 1;08155 -1;20389 -1;20606 -2;20783 -1;23935 -1;24059 -2;24116 -1;29948 -2;30156 -4;30271 -2;34428 -2;34531 -4;34642 -2;36422 -1;36525 -2;36636 -1;36697 -1;36732 -2;36765 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08153 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-212237) 67108864, degreeTerms% "08153 1;08154 -1;25338 -1;25537 -2;25604 -1;29948 -2;30156 -4;30271 -2;34428 -1;34531 -2;34642 -1;35478 -1;35542 -2;35612 -1;36422 -2;36525 -4;36636 -2;36697 -1;36732 -2;36765 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08154 B09600.65;25338 B09600.34;25537 B09600.35;25537 B09600.36;25604 B09600.63;29948 B09600.9;30156 B09600.10;30156 B09600.11;30271 B09600.12;29948 B09600.38;30156 B09600.39;30156 B09600.40;30271 B09600.41;34428 B09600.13;34531 B09600.14;34531 B09600.15;34642 B09600.16;35478 B09600.42;35542 B09600.43;35542 B09600.44;35612 B09600.45;36422 B09600.25;36525 B09600.26;36525 B09600.27;36636 B09600.28;36422 B09600.46;36525 B09600.47;36525 B09600.48;36636 B09600.49;36697 B09600.29;36732 B09600.30;36732 B09600.31;36765 B09600.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-212237) 67108864, degreeTerms% "08153 1;08154 -1;25338 -1;25537 -2;25604 -1;29948 -2;30156 -4;30271 -2;34428 -1;34531 -2;34642 -1;35478 -1;35542 -2;35612 -1;36422 -2;36525 -4;36636 -2;36697 -1;36732 -2;36765 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08157 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1205373) 33554432, degreeTerms% "08157 1;08162 -1;17425 -1;17640 -1;20608 -1;20784 -1;20617 -1;20791 -1;24061 -1;24117 -1;25547 -2;25605 -2;30158 -2;30272 -2;30191 -2;30285 -2;34542 -2;34654 -2;35550 -1;35621 -1;36536 -1;36648 -1;36545 -1;36657 -1;36733 -1;36766 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08162 B09600.33;17425 B09600.59;17640 B09600.60;20608 B09600.2;20784 B09600.4;20617 B09600.61;20791 B09600.62;24061 B09600.6;24117 B09600.8;25547 B09600.35;25605 B09600.63;30158 B09600.10;30272 B09600.12;30191 B09600.39;30285 B09600.66;34542 B09600.14;34654 B09600.16;25547 B09600.51;25605 B09600.64;30158 B09600.18;30272 B09600.20;30191 B09600.55;30285 B09600.67;34542 B09600.22;34654 B09600.24;35550 B09600.43;35621 B09600.45;36536 B09600.26;36648 B09600.28;36545 B09600.47;36657 B09600.49;36733 B09600.30;36766 B09600.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08157 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2640547) 67108864, degreeTerms% "08157 1;08161 -1;17444 -1;17640 -1;20640 -1;20784 -1;20645 -1;20791 -1;24084 -1;24117 -1;25575 -2;25605 -2;30208 -2;30272 -2;30221 -2;30285 -2;34569 -2;34654 -2;35566 -1;35621 -1;36563 -1;36648 -1;36569 -1;36657 -1;36746 -1;36766 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08161 B09600.33;17444 B09600.68;17640 B09600.60;20640 B09600.3;20784 B09600.4;20645 B09600.69;20791 B09600.62;24084 B09600.7;24117 B09600.8;25575 B09600.36;25605 B09600.63;30208 B09600.11;30272 B09600.12;30221 B09600.40;30285 B09600.66;34569 B09600.15;34654 B09600.16;25575 B09600.52;25605 B09600.64;30208 B09600.19;30272 B09600.20;30221 B09600.56;30285 B09600.67;34569 B09600.23;34654 B09600.24;35566 B09600.44;35621 B09600.45;36563 B09600.27;36648 B09600.28;36569 B09600.48;36657 B09600.49;36746 B09600.31;36766 B09600.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08157 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2886139) 67108864, degreeTerms% "08157 1;08160 -1;20391 -1;20608 -1;20640 -1;20784 -1;23937 -1;24061 -1;24084 -1;24117 -1;29950 -2;30158 -2;30208 -2;30272 -2;34429 -2;34542 -2;34569 -2;34654 -2;36423 -1;36536 -1;36563 -1;36648 -1;36698 -1;36733 -1;36746 -1;36766 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08160 B09600.33;20391 B09600.1;20608 B09600.2;20640 B09600.3;20784 B09600.4;23937 B09600.5;24061 B09600.6;24084 B09600.7;24117 B09600.8;29950 B09600.9;30158 B09600.10;30208 B09600.11;30272 B09600.12;34429 B09600.13;34542 B09600.14;34569 B09600.15;34654 B09600.16;29950 B09600.17;30158 B09600.18;30208 B09600.19;30272 B09600.20;34429 B09600.21;34542 B09600.22;34569 B09600.23;34654 B09600.24;36423 B09600.25;36536 B09600.26;36563 B09600.27;36648 B09600.28;36698 B09600.29;36733 B09600.30;36746 B09600.31;36766 B09600.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08157 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-633045) 16777216, degreeTerms% "08157 1;08159 -1;20399 -1;20617 -1;20645 -1;20791 -1;23937 -1;24061 -1;24084 -1;24117 -1;29970 -2;30191 -2;30221 -2;30285 -2;34429 -2;34542 -2;34569 -2;34654 -2;36432 -1;36545 -1;36569 -1;36657 -1;36698 -1;36733 -1;36746 -1;36766 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08159 B09600.33;20399 B09600.70;20617 B09600.61;20645 B09600.69;20791 B09600.62;23937 B09600.5;24061 B09600.6;24084 B09600.7;24117 B09600.8;29970 B09600.38;30191 B09600.39;30221 B09600.40;30285 B09600.66;34429 B09600.13;34542 B09600.14;34569 B09600.15;34654 B09600.16;29970 B09600.54;30191 B09600.55;30221 B09600.56;30285 B09600.67;34429 B09600.21;34542 B09600.22;34569 B09600.23;34654 B09600.24;36432 B09600.46;36545 B09600.47;36569 B09600.48;36657 B09600.49;36698 B09600.29;36733 B09600.30;36746 B09600.31;36766 B09600.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08157 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-449781) 67108864, degreeTerms% "08157 1;08158 -1;25347 -1;25547 -1;25575 -1;25605 -1;29950 -1;30158 -1;30208 -1;30272 -1;29970 -1;30191 -1;30221 -1;30285 -1;34429 -1;34542 -1;34569 -1;34654 -1;35479 -1;35550 -1;35566 -1;35621 -1;36423 -1;36536 -1;36563 -1;36648 -1;36432 -1;36545 -1;36569 -1;36657 -1;36698 -1;36733 -1;36746 -1;36766 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08158 B09600.65;25347 B09600.34;25547 B09600.35;25575 B09600.36;25605 B09600.63;29950 B09600.9;30158 B09600.10;30208 B09600.11;30272 B09600.12;29970 B09600.38;30191 B09600.39;30221 B09600.40;30285 B09600.66;34429 B09600.13;34542 B09600.14;34569 B09600.15;34654 B09600.16;35479 B09600.42;35550 B09600.43;35566 B09600.44;35621 B09600.45;36423 B09600.25;36536 B09600.26;36563 B09600.27;36648 B09600.28;36432 B09600.46;36545 B09600.47;36569 B09600.48;36657 B09600.49;36698 B09600.29;36733 B09600.30;36746 B09600.31;36766 B09600.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-449781) 67108864, degreeTerms% "08157 1;08158 -1;25347 -1;25547 -1;25575 -1;25605 -1;29950 -1;30158 -1;30208 -1;30272 -1;29970 -1;30191 -1;30221 -1;30285 -1;34429 -1;34542 -1;34569 -1;34654 -1;35479 -1;35550 -1;35566 -1;35621 -1;36423 -1;36536 -1;36563 -1;36648 -1;36432 -1;36545 -1;36569 -1;36657 -1;36698 -1;36733 -1;36746 -1;36766 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08163 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-677843) 33554432, degreeTerms% "08163 1;08167 -1;17426 -1;17641 -1;20609 -2;20785 -2;24062 -1;24118 -1;25548 -2;25607 -2;30161 -4;30275 -4;34543 -2;34655 -2;35551 -1;35622 -1;36537 -2;36649 -2;36734 -1;36767 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08167 B09600.33;17426 B09600.59;17641 B09600.60;20609 B09600.2;20785 B09600.4;20609 B09600.61;20785 B09600.62;24062 B09600.6;24118 B09600.8;25548 B09600.35;25607 B09600.63;30161 B09600.10;30275 B09600.12;30161 B09600.39;30275 B09600.41;34543 B09600.14;34655 B09600.16;25548 B09600.51;25607 B09600.64;30161 B09600.18;30275 B09600.20;30161 B09600.55;30275 B09600.57;34543 B09600.22;34655 B09600.24;35551 B09600.43;35622 B09600.45;36537 B09600.26;36649 B09600.28;36537 B09600.47;36649 B09600.49;36734 B09600.30;36767 B09600.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09600
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09616

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08163 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-332083) 16777216, degreeTerms% "08163 1;08166 -1;17445 -1;17641 -1;20641 -2;20785 -2;24085 -1;24118 -1;25576 -2;25607 -2;30210 -4;30275 -4;34570 -2;34655 -2;35567 -1;35622 -1;36564 -2;36649 -2;36747 -1;36767 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08166 B09600.33;17445 B09600.68;17641 B09600.60;20641 B09600.3;20785 B09600.4;20641 B09600.69;20785 B09600.62;24085 B09600.7;24118 B09600.8;25576 B09600.36;25607 B09600.63;30210 B09600.11;30275 B09600.12;30210 B09600.40;30275 B09600.41;34570 B09600.15;34655 B09600.16;25576 B09600.52;25607 B09600.64;30210 B09600.19;30275 B09600.20;30210 B09600.56;30275 B09600.57;34570 B09600.23;34655 B09600.24;35567 B09600.44;35622 B09600.45;36564 B09600.27;36649 B09600.28;36564 B09600.48;36649 B09600.49;36747 B09600.31;36767 B09600.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08163 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1175513) 67108864, degreeTerms% "08163 1;08165 -1;20392 -1;20609 -1;20641 -1;20785 -1;23938 -1;24062 -1;24085 -1;24118 -1;29952 -2;30161 -2;30210 -2;30275 -2;34430 -2;34543 -2;34570 -2;34655 -2;36424 -1;36537 -1;36564 -1;36649 -1;36699 -1;36734 -1;36747 -1;36767 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08165 B09600.0;20392 B09600.1;20609 B09600.2;20641 B09600.3;20785 B09600.4;23938 B09600.5;24062 B09600.6;24085 B09600.7;24118 B09600.8;29952 B09600.9;30161 B09600.10;30210 B09600.11;30275 B09600.12;34430 B09600.13;34543 B09600.14;34570 B09600.15;34655 B09600.16;29952 B09600.17;30161 B09600.18;30210 B09600.19;30275 B09600.20;34430 B09600.21;34543 B09600.22;34570 B09600.23;34655 B09600.24;36424 B09600.25;36537 B09600.26;36564 B09600.27;36649 B09600.28;36699 B09600.29;36734 B09600.30;36747 B09600.31;36767 B09600.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1175513) 67108864, degreeTerms% "08163 1;08165 -1;20392 -1;20609 -1;20641 -1;20785 -1;23938 -1;24062 -1;24085 -1;24118 -1;29952 -2;30161 -2;30210 -2;30275 -2;34430 -2;34543 -2;34570 -2;34655 -2;36424 -1;36537 -1;36564 -1;36649 -1;36699 -1;36734 -1;36747 -1;36767 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08163 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-27193) 16777216, degreeTerms% "08163 1;08164 -1;25348 -1;25548 -1;25576 -1;25607 -1;29952 -2;30161 -2;30210 -2;30275 -2;34430 -1;34543 -1;34570 -1;34655 -1;35480 -1;35551 -1;35567 -1;35622 -1;36424 -2;36537 -2;36564 -2;36649 -2;36699 -1;36734 -1;36747 -1;36767 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08164 B09600.65;25348 B09600.34;25548 B09600.35;25576 B09600.36;25607 B09600.63;29952 B09600.9;30161 B09600.10;30210 B09600.11;30275 B09600.12;29952 B09600.38;30161 B09600.39;30210 B09600.40;30275 B09600.41;34430 B09600.13;34543 B09600.14;34570 B09600.15;34655 B09600.16;35480 B09600.42;35551 B09600.43;35567 B09600.44;35622 B09600.45;36424 B09600.25;36537 B09600.26;36564 B09600.27;36649 B09600.28;36424 B09600.46;36537 B09600.47;36564 B09600.48;36649 B09600.49;36699 B09600.29;36734 B09600.30;36747 B09600.31;36767 B09600.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-27193) 16777216, degreeTerms% "08163 1;08164 -1;25348 -1;25548 -1;25576 -1;25607 -1;29952 -2;30161 -2;30210 -2;30275 -2;34430 -1;34543 -1;34570 -1;34655 -1;35480 -1;35551 -1;35567 -1;35622 -1;36424 -2;36537 -2;36564 -2;36649 -2;36699 -1;36734 -1;36747 -1;36767 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08168 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1940291) 67108864, degreeTerms% "08168 1;08174 -1;17427 -1;17642 -1;20611 -1;20786 -1;20619 -1;20793 -1;24064 -1;24119 -1;25539 -1;25606 -1;30160 -1;30274 -1;30182 -1;30286 -1;34544 -1;34656 -1;25550 -1;25608 -1;30162 -1;30276 -1;30192 -1;30287 -1;34545 -1;34657 -1;35552 -1;35623 -1;36538 -1;36650 -1;36546 -1;36658 -1;36735 -1;36768 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08174 B09600.33;17427 B09600.59;17642 B09600.60;20611 B09600.2;20786 B09600.4;20619 B09600.61;20793 B09600.62;24064 B09600.6;24119 B09600.8;25539 B09600.35;25606 B09600.37;30160 B09600.10;30274 B09600.12;30182 B09600.39;30286 B09600.41;34544 B09600.14;34656 B09600.16;25550 B09600.51;25608 B09600.64;30162 B09600.18;30276 B09600.20;30192 B09600.55;30287 B09600.67;34545 B09600.22;34657 B09600.24;35552 B09600.43;35623 B09600.45;36538 B09600.26;36650 B09600.28;36546 B09600.47;36658 B09600.49;36735 B09600.30;36768 B09600.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08168 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-937999) 67108864, degreeTerms% "08168 1;08173 -1;17446 -1;17642 -1;20642 -1;20786 -1;20646 -1;20793 -1;24086 -1;24119 -1;25571 -1;25606 -1;30209 -1;30274 -1;30216 -1;30286 -1;34571 -1;34656 -1;25577 -1;25608 -1;30211 -1;30276 -1;30222 -1;30287 -1;34572 -1;34657 -1;35568 -1;35623 -1;36565 -1;36650 -1;36570 -1;36658 -1;36748 -1;36768 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08173 B09600.33;17446 B09600.68;17642 B09600.60;20642 B09600.3;20786 B09600.4;20646 B09600.69;20793 B09600.62;24086 B09600.7;24119 B09600.8;25571 B09600.36;25606 B09600.37;30209 B09600.11;30274 B09600.12;30216 B09600.40;30286 B09600.41;34571 B09600.15;34656 B09600.16;25577 B09600.52;25608 B09600.64;30211 B09600.19;30276 B09600.20;30222 B09600.56;30287 B09600.67;34572 B09600.23;34657 B09600.24;35568 B09600.44;35623 B09600.45;36565 B09600.27;36650 B09600.28;36570 B09600.48;36658 B09600.49;36748 B09600.31;36768 B09600.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08168 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-22915) 1048576, degreeTerms% "08168 1;08172 -1;20393 -1;20611 -1;20642 -1;20786 -1;23939 -1;24064 -1;24086 -1;24119 -1;29951 -1;30160 -1;30209 -1;30274 -1;34431 -1;34544 -1;34571 -1;34656 -1;29953 -1;30162 -1;30211 -1;30276 -1;34432 -1;34545 -1;34572 -1;34657 -1;36425 -1;36538 -1;36565 -1;36650 -1;36700 -1;36735 -1;36748 -1;36768 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08172 B09600.33;20393 B09600.1;20611 B09600.2;20642 B09600.3;20786 B09600.4;23939 B09600.5;24064 B09600.6;24086 B09600.7;24119 B09600.8;29951 B09600.9;30160 B09600.10;30209 B09600.11;30274 B09600.12;34431 B09600.13;34544 B09600.14;34571 B09600.15;34656 B09600.16;29953 B09600.17;30162 B09600.18;30211 B09600.19;30276 B09600.20;34432 B09600.21;34545 B09600.22;34572 B09600.23;34657 B09600.24;36425 B09600.25;36538 B09600.26;36565 B09600.27;36650 B09600.28;36700 B09600.29;36735 B09600.30;36748 B09600.31;36768 B09600.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08168 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-272177) 16777216, degreeTerms% "08168 1;08171 -1;20400 -1;20619 -1;20646 -1;20793 -1;23939 -1;24064 -1;24086 -1;24119 -1;29962 -1;30182 -1;30216 -1;30286 -1;34431 -1;34544 -1;34571 -1;34656 -1;29971 -1;30192 -1;30222 -1;30287 -1;34432 -1;34545 -1;34572 -1;34657 -1;36433 -1;36546 -1;36570 -1;36658 -1;36700 -1;36735 -1;36748 -1;36768 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08171 B09600.33;20400 B09600.70;20619 B09600.61;20646 B09600.69;20793 B09600.62;23939 B09600.5;24064 B09600.6;24086 B09600.7;24119 B09600.8;29962 B09600.38;30182 B09600.39;30216 B09600.40;30286 B09600.41;34431 B09600.13;34544 B09600.14;34571 B09600.15;34656 B09600.16;29971 B09600.54;30192 B09600.55;30222 B09600.56;30287 B09600.67;34432 B09600.21;34545 B09600.22;34572 B09600.23;34657 B09600.24;36433 B09600.46;36546 B09600.47;36570 B09600.48;36658 B09600.49;36700 B09600.29;36735 B09600.30;36748 B09600.31;36768 B09600.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08168 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-622105) 33554432, degreeTerms% "08168 1;08170 -1;25340 -1;25539 -1;25571 -1;25606 -1;29951 -1;30160 -1;30209 -1;30274 -1;29962 -1;30182 -1;30216 -1;30286 -1;34431 -1;34544 -1;34571 -1;34656 -1;35481 -1;35552 -1;35568 -1;35623 -1;36425 -1;36538 -1;36565 -1;36650 -1;36433 -1;36546 -1;36570 -1;36658 -1;36700 -1;36735 -1;36748 -1;36768 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08170 B09600.33;25340 B09600.34;25539 B09600.35;25571 B09600.36;25606 B09600.37;29951 B09600.9;30160 B09600.10;30209 B09600.11;30274 B09600.12;29962 B09600.38;30182 B09600.39;30216 B09600.40;30286 B09600.41;34431 B09600.13;34544 B09600.14;34571 B09600.15;34656 B09600.16;35481 B09600.42;35552 B09600.43;35568 B09600.44;35623 B09600.45;36425 B09600.25;36538 B09600.26;36565 B09600.27;36650 B09600.28;36433 B09600.46;36546 B09600.47;36570 B09600.48;36658 B09600.49;36700 B09600.29;36735 B09600.30;36748 B09600.31;36768 B09600.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08168 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-356739) 33554432, degreeTerms% "08168 1;08169 -1;25349 -1;25550 -1;25577 -1;25608 -1;29953 -1;30162 -1;30211 -1;30276 -1;29971 -1;30192 -1;30222 -1;30287 -1;34432 -1;34545 -1;34572 -1;34657 -1;35481 -1;35552 -1;35568 -1;35623 -1;36425 -1;36538 -1;36565 -1;36650 -1;36433 -1;36546 -1;36570 -1;36658 -1;36700 -1;36735 -1;36748 -1;36768 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08169 B09600.33;25349 B09600.50;25550 B09600.51;25577 B09600.52;25608 B09600.64;29953 B09600.17;30162 B09600.18;30211 B09600.19;30276 B09600.20;29971 B09600.54;30192 B09600.55;30222 B09600.56;30287 B09600.67;34432 B09600.21;34545 B09600.22;34572 B09600.23;34657 B09600.24;35481 B09600.42;35552 B09600.43;35568 B09600.44;35623 B09600.45;36425 B09600.25;36538 B09600.26;36565 B09600.27;36650 B09600.28;36433 B09600.46;36546 B09600.47;36570 B09600.48;36658 B09600.49;36700 B09600.29;36735 B09600.30;36748 B09600.31;36768 B09600.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08175 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-182187) 8388608, degreeTerms% "08175 1;08179 -1;17429 -1;17643 -1;20612 -1;20787 -1;20621 -1;20794 -1;24065 -1;24120 -1;25552 -2;25609 -2;30163 -2;30277 -2;30195 -2;30288 -2;34546 -2;34658 -2;35553 -1;35624 -1;36539 -1;36651 -1;36548 -1;36659 -1;36736 -1;36769 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08179 B09600.58;17429 B09600.59;17643 B09600.60;20612 B09600.2;20787 B09600.4;20621 B09600.61;20794 B09600.62;24065 B09600.6;24120 B09600.8;25552 B09600.35;25609 B09600.63;30163 B09600.10;30277 B09600.12;30195 B09600.39;30288 B09600.66;34546 B09600.14;34658 B09600.16;25552 B09600.51;25609 B09600.64;30163 B09600.18;30277 B09600.20;30195 B09600.55;30288 B09600.67;34546 B09600.22;34658 B09600.24;35553 B09600.43;35624 B09600.45;36539 B09600.26;36651 B09600.28;36548 B09600.47;36659 B09600.49;36736 B09600.30;36769 B09600.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-182187) 8388608, degreeTerms% "08175 1;08179 -1;17429 -1;17643 -1;20612 -1;20787 -1;20621 -1;20794 -1;24065 -1;24120 -1;25552 -2;25609 -2;30163 -2;30277 -2;30195 -2;30288 -2;34546 -2;34658 -2;35553 -1;35624 -1;36539 -1;36651 -1;36548 -1;36659 -1;36736 -1;36769 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08175 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (309375) 67108864, degreeTerms% "08175 1;08178 -1;20394 -1;20612 -2;20787 -1;23940 -1;24065 -2;24120 -1;29954 -2;30163 -4;30277 -2;34433 -2;34546 -4;34658 -2;36426 -1;36539 -2;36651 -1;36701 -1;36736 -2;36769 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08178 B09600.33;20394 B09600.1;20612 B09600.2;20612 B09600.3;20787 B09600.4;23940 B09600.5;24065 B09600.6;24065 B09600.7;24120 B09600.8;29954 B09600.9;30163 B09600.10;30163 B09600.11;30277 B09600.12;34433 B09600.13;34546 B09600.14;34546 B09600.15;34658 B09600.16;29954 B09600.17;30163 B09600.18;30163 B09600.19;30277 B09600.20;34433 B09600.21;34546 B09600.22;34546 B09600.23;34658 B09600.24;36426 B09600.25;36539 B09600.26;36539 B09600.27;36651 B09600.28;36701 B09600.29;36736 B09600.30;36736 B09600.31;36769 B09600.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08175 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-204477) 33554432, degreeTerms% "08175 1;08177 -1;20401 -1;20621 -2;20794 -1;23940 -1;24065 -2;24120 -1;29972 -2;30195 -4;30288 -2;34433 -2;34546 -4;34658 -2;36434 -1;36548 -2;36659 -1;36701 -1;36736 -2;36769 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08177 B09600.33;20401 B09600.70;20621 B09600.61;20621 B09600.69;20794 B09600.62;23940 B09600.5;24065 B09600.6;24065 B09600.7;24120 B09600.8;29972 B09600.38;30195 B09600.39;30195 B09600.40;30288 B09600.66;34433 B09600.13;34546 B09600.14;34546 B09600.15;34658 B09600.16;29972 B09600.54;30195 B09600.55;30195 B09600.56;30288 B09600.67;34433 B09600.21;34546 B09600.22;34546 B09600.23;34658 B09600.24;36434 B09600.46;36548 B09600.47;36548 B09600.48;36659 B09600.49;36701 B09600.29;36736 B09600.30;36736 B09600.31;36769 B09600.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08175 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (439581) 67108864, degreeTerms% "08175 1;08176 -1;25350 -1;25552 -2;25609 -1;29954 -1;30163 -2;30277 -1;29972 -1;30195 -2;30288 -1;34433 -1;34546 -2;34658 -1;35482 -1;35553 -2;35624 -1;36426 -1;36539 -2;36651 -1;36434 -1;36548 -2;36659 -1;36701 -1;36736 -2;36769 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08176 B09600.65;25350 B09600.34;25552 B09600.35;25552 B09600.36;25609 B09600.63;29954 B09600.9;30163 B09600.10;30163 B09600.11;30277 B09600.12;29972 B09600.38;30195 B09600.39;30195 B09600.40;30288 B09600.66;34433 B09600.13;34546 B09600.14;34546 B09600.15;34658 B09600.16;35482 B09600.42;35553 B09600.43;35553 B09600.44;35624 B09600.45;36426 B09600.25;36539 B09600.26;36539 B09600.27;36651 B09600.28;36434 B09600.46;36548 B09600.47;36548 B09600.48;36659 B09600.49;36701 B09600.29;36736 B09600.30;36736 B09600.31;36769 B09600.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09616
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09632

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08175 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (439581) 67108864, degreeTerms% "08175 1;08176 -1;25350 -1;25552 -2;25609 -1;29954 -1;30163 -2;30277 -1;29972 -1;30195 -2;30288 -1;34433 -1;34546 -2;34658 -1;35482 -1;35553 -2;35624 -1;36426 -1;36539 -2;36651 -1;36434 -1;36548 -2;36659 -1;36701 -1;36736 -2;36769 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08176 B09600.65;25350 B09600.34;25552 B09600.35;25552 B09600.36;25609 B09600.63;29954 B09600.9;30163 B09600.10;30163 B09600.11;30277 B09600.12;29972 B09600.38;30195 B09600.39;30195 B09600.40;30288 B09600.66;34433 B09600.13;34546 B09600.14;34546 B09600.15;34658 B09600.16;35482 B09600.42;35553 B09600.43;35553 B09600.44;35624 B09600.45;36426 B09600.25;36539 B09600.26;36539 B09600.27;36651 B09600.28;36434 B09600.46;36548 B09600.47;36548 B09600.48;36659 B09600.49;36701 B09600.29;36736 B09600.30;36736 B09600.31;36769 B09600.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08180 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (123561) 33554432, degreeTerms% "08180 1;08183 -1;17430 -1;17644 -1;20613 -1;20788 -2;20620 -1;24066 -1;24121 -1;25553 -2;25611 -2;30165 -2;30280 -4;30193 -2;34547 -2;34659 -2;35554 -1;35625 -1;36540 -1;36652 -2;36547 -1;36737 -1;36770 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08183 B09600.71;17430 B09600.59;17644 B09600.60;20613 B09600.2;20788 B09600.4;20620 B09600.61;20788 B09600.72;24066 B09600.6;24121 B09600.8;25553 B09600.35;25611 B09600.63;30165 B09600.10;30280 B09600.12;30193 B09600.39;30280 B09600.73;34547 B09600.14;34659 B09600.16;25553 B09600.51;25611 B09600.64;30165 B09600.18;30280 B09600.20;30193 B09600.55;30280 B09600.74;34547 B09600.22;34659 B09600.24;35554 B09600.43;35625 B09600.45;36540 B09600.26;36652 B09600.28;36547 B09600.47;36652 B09600.75;36737 B09600.30;36770 B09600.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08180 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (123561) 33554432, degreeTerms% "08180 1;08183 -1;17430 -1;17644 -1;20620 -1;20788 -2;20613 -1;24066 -1;24121 -1;25553 -2;25611 -2;30193 -2;30280 -4;30165 -2;34547 -2;34659 -2;35554 -1;35625 -1;36547 -1;36652 -2;36540 -1;36737 -1;36770 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08183 B09600.71;17430 B09600.59;17644 B09600.60;20613 B09600.2;20788 B09600.4;20620 B09600.61;20788 B09600.72;24066 B09600.6;24121 B09600.8;25553 B09600.35;25611 B09600.63;30165 B09600.10;30280 B09600.12;30193 B09600.39;30280 B09600.73;34547 B09600.14;34659 B09600.16;25553 B09600.51;25611 B09600.64;30165 B09600.18;30280 B09600.20;30193 B09600.55;30280 B09600.74;34547 B09600.22;34659 B09600.24;35554 B09600.43;35625 B09600.45;36540 B09600.26;36652 B09600.28;36547 B09600.47;36652 B09600.75;36737 B09600.30;36770 B09600.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08180 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-67789) 67108864, degreeTerms% "08180 1;08182 -1;20395 -1;20613 -1;20620 -1;20788 -1;23941 -1;24066 -2;24121 -1;29956 -2;30165 -2;30193 -2;30280 -2;34434 -2;34547 -4;34659 -2;36427 -1;36540 -1;36547 -1;36652 -1;36702 -1;36737 -2;36770 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08182 B09600.71;20395 B09600.1;20613 B09600.2;20620 B09600.3;20788 B09600.4;23941 B09600.5;24066 B09600.6;24066 B09600.76;24121 B09600.8;29956 B09600.9;30165 B09600.10;30193 B09600.11;30280 B09600.12;34434 B09600.13;34547 B09600.14;34547 B09600.77;34659 B09600.16;29956 B09600.17;30165 B09600.18;30193 B09600.19;30280 B09600.20;34434 B09600.21;34547 B09600.22;34547 B09600.78;34659 B09600.24;36427 B09600.25;36540 B09600.26;36547 B09600.27;36652 B09600.28;36702 B09600.29;36737 B09600.30;36737 B09600.79;36770 B09600.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08180 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-67789) 67108864, degreeTerms% "08180 1;08182 -1;20395 -1;20620 -1;20613 -1;20788 -1;23941 -1;24066 -2;24121 -1;29956 -2;30193 -2;30165 -2;30280 -2;34434 -2;34547 -4;34659 -2;36427 -1;36547 -1;36540 -1;36652 -1;36702 -1;36737 -2;36770 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08182 B09600.71;20395 B09600.1;20613 B09600.2;20620 B09600.3;20788 B09600.4;23941 B09600.5;24066 B09600.6;24066 B09600.76;24121 B09600.8;29956 B09600.9;30165 B09600.10;30193 B09600.11;30280 B09600.12;34434 B09600.13;34547 B09600.14;34547 B09600.77;34659 B09600.16;29956 B09600.17;30165 B09600.18;30193 B09600.19;30280 B09600.20;34434 B09600.21;34547 B09600.22;34547 B09600.78;34659 B09600.24;36427 B09600.25;36540 B09600.26;36547 B09600.27;36652 B09600.28;36702 B09600.29;36737 B09600.30;36737 B09600.79;36770 B09600.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08180 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1875077) 33554432, degreeTerms% "08180 1;08181 -1;25351 -1;25553 -2;25611 -1;29956 -2;30165 -2;30193 -2;30280 -2;34434 -1;34547 -2;34659 -1;35483 -1;35554 -2;35625 -1;36427 -2;36540 -2;36547 -2;36652 -2;36702 -1;36737 -2;36770 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08181 B09600.65;25351 B09600.34;25553 B09600.35;25553 B09600.80;25611 B09600.63;29956 B09600.9;30165 B09600.10;30193 B09600.11;30280 B09600.12;29956 B09600.81;30193 B09600.39;30165 B09600.40;30280 B09600.73;34434 B09600.13;34547 B09600.14;34547 B09600.77;34659 B09600.16;35483 B09600.42;35554 B09600.43;35554 B09600.82;35625 B09600.45;36427 B09600.25;36540 B09600.26;36547 B09600.27;36652 B09600.28;36427 B09600.83;36547 B09600.47;36540 B09600.48;36652 B09600.75;36702 B09600.29;36737 B09600.30;36737 B09600.79;36770 B09600.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1875077) 33554432, degreeTerms% "08180 1;08181 -1;25351 -1;25553 -2;25611 -1;29956 -2;30165 -2;30193 -2;30280 -2;34434 -1;34547 -2;34659 -1;35483 -1;35554 -2;35625 -1;36427 -2;36540 -2;36547 -2;36652 -2;36702 -1;36737 -2;36770 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08184 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-617865) 67108864, degreeTerms% "08184 1;08190 -1;17431 -1;17645 -1;20614 -1;20789 -1;20622 -1;20796 -1;24067 -1;24122 -1;25551 -1;25610 -1;30164 -1;30279 -1;30194 -1;30289 -1;34548 -1;34660 -1;25554 -1;25612 -1;30166 -1;30281 -1;30196 -1;30290 -1;34549 -1;34661 -1;35555 -1;35626 -1;36541 -1;36653 -1;36549 -1;36660 -1;36738 -1;36771 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08190 B09600.33;17431 B09600.59;17645 B09600.60;20614 B09600.2;20789 B09600.4;20622 B09600.61;20796 B09600.62;24067 B09600.6;24122 B09600.8;25551 B09600.35;25610 B09600.63;30164 B09600.10;30279 B09600.12;30194 B09600.39;30289 B09600.66;34548 B09600.14;34660 B09600.16;25554 B09600.51;25612 B09600.64;30166 B09600.18;30281 B09600.20;30196 B09600.55;30290 B09600.67;34549 B09600.22;34661 B09600.24;35555 B09600.43;35626 B09600.45;36541 B09600.26;36653 B09600.28;36549 B09600.47;36660 B09600.49;36738 B09600.30;36771 B09600.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08184 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-486399) 67108864, degreeTerms% "08184 1;08189 -1;17436 -1;17645 -1;20634 -1;20789 -1;20635 -1;20796 -1;24079 -1;24122 -1;25543 -1;25610 -1;30184 -1;30279 -1;30186 -1;30289 -1;34556 -1;34660 -1;25566 -1;25612 -1;30201 -1;30281 -1;30203 -1;30290 -1;34563 -1;34661 -1;35560 -1;35626 -1;36555 -1;36653 -1;36556 -1;36660 -1;36742 -1;36771 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08189 B09600.33;17436 B09600.68;17645 B09600.60;20634 B09600.3;20789 B09600.4;20635 B09600.69;20796 B09600.62;24079 B09600.7;24122 B09600.8;25543 B09600.36;25610 B09600.63;30184 B09600.11;30279 B09600.12;30186 B09600.40;30289 B09600.66;34556 B09600.15;34660 B09600.16;25566 B09600.52;25612 B09600.64;30201 B09600.19;30281 B09600.20;30203 B09600.56;30290 B09600.67;34563 B09600.23;34661 B09600.24;35560 B09600.44;35626 B09600.45;36555 B09600.27;36653 B09600.28;36556 B09600.48;36660 B09600.49;36742 B09600.31;36771 B09600.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08184 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-148945) 16777216, degreeTerms% "08184 1;08188 -1;20396 -1;20614 -1;20634 -1;20789 -1;23942 -1;24067 -1;24079 -1;24122 -1;29955 -1;30164 -1;30184 -1;30279 -1;34435 -1;34548 -1;34556 -1;34660 -1;29957 -1;30166 -1;30201 -1;30281 -1;34436 -1;34549 -1;34563 -1;34661 -1;36428 -1;36541 -1;36555 -1;36653 -1;36703 -1;36738 -1;36742 -1;36771 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08188 B09600.33;20396 B09600.1;20614 B09600.2;20634 B09600.3;20789 B09600.4;23942 B09600.5;24067 B09600.6;24079 B09600.7;24122 B09600.8;29955 B09600.9;30164 B09600.10;30184 B09600.11;30279 B09600.12;34435 B09600.13;34548 B09600.14;34556 B09600.15;34660 B09600.16;29957 B09600.17;30166 B09600.18;30201 B09600.19;30281 B09600.20;34436 B09600.21;34549 B09600.22;34563 B09600.23;34661 B09600.24;36428 B09600.25;36541 B09600.26;36555 B09600.27;36653 B09600.28;36703 B09600.29;36738 B09600.30;36742 B09600.31;36771 B09600.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08184 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1352207) 67108864, degreeTerms% "08184 1;08187 -1;20402 -1;20622 -1;20635 -1;20796 -1;23942 -1;24067 -1;24079 -1;24122 -1;29965 -1;30194 -1;30186 -1;30289 -1;34435 -1;34548 -1;34556 -1;34660 -1;29973 -1;30196 -1;30203 -1;30290 -1;34436 -1;34549 -1;34563 -1;34661 -1;36435 -1;36549 -1;36556 -1;36660 -1;36703 -1;36738 -1;36742 -1;36771 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08187 B09600.33;20402 B09600.70;20622 B09600.61;20635 B09600.69;20796 B09600.62;23942 B09600.5;24067 B09600.6;24079 B09600.7;24122 B09600.8;29965 B09600.81;30194 B09600.39;30186 B09600.40;30289 B09600.66;34435 B09600.13;34548 B09600.14;34556 B09600.15;34660 B09600.16;29973 B09600.54;30196 B09600.55;30203 B09600.56;30290 B09600.67;34436 B09600.21;34549 B09600.22;34563 B09600.23;34661 B09600.24;36435 B09600.46;36549 B09600.47;36556 B09600.48;36660 B09600.49;36703 B09600.29;36738 B09600.30;36742 B09600.31;36771 B09600.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08184 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2828199) 67108864, degreeTerms% "08184 1;08186 -1;25343 -1;25551 -1;25543 -1;25610 -1;29955 -1;30164 -1;30184 -1;30279 -1;29965 -1;30194 -1;30186 -1;30289 -1;34435 -1;34548 -1;34556 -1;34660 -1;35484 -1;35555 -1;35560 -1;35626 -1;36428 -1;36541 -1;36555 -1;36653 -1;36435 -1;36549 -1;36556 -1;36660 -1;36703 -1;36738 -1;36742 -1;36771 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08186 B09600.33;25343 B09600.84;25551 B09600.35;25543 B09600.36;25610 B09600.63;29955 B09600.9;30164 B09600.10;30184 B09600.11;30279 B09600.12;29965 B09600.81;30194 B09600.39;30186 B09600.40;30289 B09600.66;34435 B09600.13;34548 B09600.14;34556 B09600.15;34660 B09600.16;35484 B09600.42;35555 B09600.43;35560 B09600.44;35626 B09600.45;36428 B09600.25;36541 B09600.26;36555 B09600.27;36653 B09600.28;36435 B09600.46;36549 B09600.47;36556 B09600.48;36660 B09600.49;36703 B09600.29;36738 B09600.30;36742 B09600.31;36771 B09600.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08184 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1399875) 33554432, degreeTerms% "08184 1;08185 -1;25352 -1;25554 -1;25566 -1;25612 -1;29957 -1;30166 -1;30201 -1;30281 -1;29973 -1;30196 -1;30203 -1;30290 -1;34436 -1;34549 -1;34563 -1;34661 -1;35484 -1;35555 -1;35560 -1;35626 -1;36428 -1;36541 -1;36555 -1;36653 -1;36435 -1;36549 -1;36556 -1;36660 -1;36703 -1;36738 -1;36742 -1;36771 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08185 B09600.33;25352 B09600.50;25554 B09600.51;25566 B09600.52;25612 B09600.64;29957 B09600.17;30166 B09600.18;30201 B09600.19;30281 B09600.20;29973 B09600.54;30196 B09600.55;30203 B09600.56;30290 B09600.67;34436 B09600.21;34549 B09600.22;34563 B09600.23;34661 B09600.24;35484 B09600.42;35555 B09600.43;35560 B09600.44;35626 B09600.45;36428 B09600.25;36541 B09600.26;36555 B09600.27;36653 B09600.28;36435 B09600.46;36549 B09600.47;36556 B09600.48;36660 B09600.49;36703 B09600.29;36738 B09600.30;36742 B09600.31;36771 B09600.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08191 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1090621) 67108864, degreeTerms% "08191 1;08196 -1;17432 -1;17646 -1;20615 -1;20790 -1;20623 -1;20797 -1;24068 -1;24123 -1;25556 -2;25613 -2;30168 -2;30283 -2;30198 -2;30293 -2;34553 -2;34665 -2;35557 -1;35628 -1;36544 -1;36656 -1;36552 -1;36663 -1;36739 -1;36772 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08196 B09600.33;17432 B09600.59;17646 B09600.60;20615 B09600.2;20790 B09600.4;20623 B09600.61;20797 B09600.62;24068 B09600.6;24123 B09600.8;25556 B09600.35;25613 B09600.63;30168 B09600.10;30283 B09600.12;30198 B09600.39;30293 B09600.66;34553 B09600.14;34665 B09600.16;25556 B09600.51;25613 B09600.64;30168 B09600.18;30283 B09600.20;30198 B09600.55;30293 B09600.67;34553 B09600.22;34665 B09600.24;35557 B09600.43;35628 B09600.45;36544 B09600.26;36656 B09600.28;36552 B09600.47;36663 B09600.49;36739 B09600.30;36772 B09600.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08191 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-638503) 33554432, degreeTerms% "08191 1;08195 -1;17447 -1;17646 -1;20643 -1;20790 -1;20647 -1;20797 -1;24087 -1;24123 -1;25579 -2;25613 -2;30213 -2;30283 -2;30224 -2;30293 -2;34576 -2;34665 -2;35570 -1;35628 -1;36568 -1;36656 -1;36573 -1;36663 -1;36752 -1;36772 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08195 B09600.33;17447 B09600.68;17646 B09600.60;20643 B09600.3;20790 B09600.4;20647 B09600.69;20797 B09600.62;24087 B09600.7;24123 B09600.8;25579 B09600.36;25613 B09600.63;30213 B09600.11;30283 B09600.12;30224 B09600.40;30293 B09600.66;34576 B09600.15;34665 B09600.16;25579 B09600.52;25613 B09600.64;30213 B09600.19;30283 B09600.20;30224 B09600.56;30293 B09600.67;34576 B09600.23;34665 B09600.24;35570 B09600.44;35628 B09600.45;36568 B09600.27;36656 B09600.28;36573 B09600.48;36663 B09600.49;36752 B09600.31;36772 B09600.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08191 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-163999) 8388608, degreeTerms% "08191 1;08194 -1;20397 -1;20615 -1;20643 -1;20790 -1;23943 -1;24068 -1;24087 -1;24123 -1;29959 -2;30168 -2;30213 -2;30283 -2;34440 -2;34553 -2;34576 -2;34665 -2;36431 -1;36544 -1;36568 -1;36656 -1;36707 -1;36739 -1;36752 -1;36772 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08194 B09600.33;20397 B09600.1;20615 B09600.2;20643 B09600.3;20790 B09600.4;23943 B09600.5;24068 B09600.6;24087 B09600.7;24123 B09600.8;29959 B09600.9;30168 B09600.10;30213 B09600.11;30283 B09600.12;34440 B09600.13;34553 B09600.14;34576 B09600.15;34665 B09600.16;29959 B09600.17;30168 B09600.18;30213 B09600.19;30283 B09600.20;34440 B09600.21;34553 B09600.22;34576 B09600.23;34665 B09600.24;36431 B09600.25;36544 B09600.26;36568 B09600.27;36656 B09600.28;36707 B09600.29;36739 B09600.30;36752 B09600.31;36772 B09600.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09632
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09648

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08191 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-507569) 67108864, degreeTerms% "08191 1;08193 -1;20403 -1;20623 -1;20647 -1;20797 -1;23943 -1;24068 -1;24087 -1;24123 -1;29975 -2;30198 -2;30224 -2;30293 -2;34440 -2;34553 -2;34576 -2;34665 -2;36438 -1;36552 -1;36573 -1;36663 -1;36707 -1;36739 -1;36752 -1;36772 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08193 B09600.33;20403 B09600.70;20623 B09600.61;20647 B09600.69;20797 B09600.62;23943 B09600.5;24068 B09600.6;24087 B09600.7;24123 B09600.8;29975 B09600.38;30198 B09600.39;30224 B09600.40;30293 B09600.66;34440 B09600.13;34553 B09600.14;34576 B09600.15;34665 B09600.16;29975 B09600.54;30198 B09600.55;30224 B09600.56;30293 B09600.67;34440 B09600.21;34553 B09600.22;34576 B09600.23;34665 B09600.24;36438 B09600.46;36552 B09600.47;36573 B09600.48;36663 B09600.49;36707 B09600.29;36739 B09600.30;36752 B09600.31;36772 B09600.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08191 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (80887) 67108864, degreeTerms% "08191 1;08192 -1;25354 -1;25556 -1;25579 -1;25613 -1;29959 -1;30168 -1;30213 -1;30283 -1;29975 -1;30198 -1;30224 -1;30293 -1;34440 -1;34553 -1;34576 -1;34665 -1;35486 -1;35557 -1;35570 -1;35628 -1;36431 -1;36544 -1;36568 -1;36656 -1;36438 -1;36552 -1;36573 -1;36663 -1;36707 -1;36739 -1;36752 -1;36772 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08192 B09600.65;25354 B09600.34;25556 B09600.35;25579 B09600.36;25613 B09600.63;29959 B09600.9;30168 B09600.10;30213 B09600.11;30283 B09600.12;29975 B09600.38;30198 B09600.39;30224 B09600.40;30293 B09600.66;34440 B09600.13;34553 B09600.14;34576 B09600.15;34665 B09600.16;35486 B09600.42;35557 B09600.43;35570 B09600.44;35628 B09600.45;36431 B09600.25;36544 B09600.26;36568 B09600.27;36656 B09600.28;36438 B09600.46;36552 B09600.47;36573 B09600.48;36663 B09600.49;36707 B09600.29;36739 B09600.30;36752 B09600.31;36772 B09600.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (80887) 67108864, degreeTerms% "08191 1;08192 -1;25354 -1;25556 -1;25579 -1;25613 -1;29959 -1;30168 -1;30213 -1;30283 -1;29975 -1;30198 -1;30224 -1;30293 -1;34440 -1;34553 -1;34576 -1;34665 -1;35486 -1;35557 -1;35570 -1;35628 -1;36431 -1;36544 -1;36568 -1;36656 -1;36438 -1;36552 -1;36573 -1;36663 -1;36707 -1;36739 -1;36752 -1;36772 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08197 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2068539) 67108864, degreeTerms% "08197 1;08202 -1;17433 -1;17647 -1;20632 -2;20799 -2;24077 -1;24125 -1;25538 -1;25605 -1;30181 -2;30285 -2;34554 -1;34666 -1;25564 -1;25615 -1;30200 -2;30294 -2;34562 -1;34673 -1;35558 -1;35629 -1;36553 -2;36664 -2;36740 -1;36773 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08202 B09600.33;17433 B09600.59;17647 B09600.60;20632 B09600.2;20799 B09600.4;20632 B09600.61;20799 B09600.62;24077 B09600.6;24125 B09600.8;25538 B09600.35;25605 B09600.37;30181 B09600.10;30285 B09600.12;30181 B09600.39;30285 B09600.41;34554 B09600.14;34666 B09600.16;25564 B09600.51;25615 B09600.53;30200 B09600.18;30294 B09600.20;30200 B09600.55;30294 B09600.57;34562 B09600.22;34673 B09600.24;35558 B09600.43;35629 B09600.45;36553 B09600.26;36664 B09600.28;36553 B09600.47;36664 B09600.49;36740 B09600.30;36773 B09600.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08197 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-577397) 16777216, degreeTerms% "08197 1;08201 -1;17448 -1;17647 -1;20649 -2;20799 -2;24090 -1;24125 -1;25570 -1;25605 -1;30215 -2;30285 -2;34577 -1;34666 -1;25580 -1;25615 -1;30226 -2;30294 -2;34582 -1;34673 -1;35571 -1;35629 -1;36574 -2;36664 -2;36753 -1;36773 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08201 B09600.33;17448 B09600.68;17647 B09600.60;20649 B09600.3;20799 B09600.4;20649 B09600.69;20799 B09600.62;24090 B09600.7;24125 B09600.8;25570 B09600.36;25605 B09600.37;30215 B09600.11;30285 B09600.12;30215 B09600.40;30285 B09600.41;34577 B09600.15;34666 B09600.16;25580 B09600.52;25615 B09600.53;30226 B09600.19;30294 B09600.20;30226 B09600.56;30294 B09600.57;34582 B09600.23;34673 B09600.24;35571 B09600.44;35629 B09600.45;36574 B09600.27;36664 B09600.28;36574 B09600.48;36664 B09600.49;36753 B09600.31;36773 B09600.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08197 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1628997) 67108864, degreeTerms% "08197 1;08200 -1;20405 -1;20632 -1;20649 -1;20799 -1;23946 -1;24077 -1;24090 -1;24125 -1;29961 -1;30181 -1;30215 -1;30285 -1;34441 -1;34554 -1;34577 -1;34666 -1;29977 -1;30200 -1;30226 -1;30294 -1;34448 -1;34562 -1;34582 -1;34673 -1;36439 -1;36553 -1;36574 -1;36664 -1;36708 -1;36740 -1;36753 -1;36773 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08200 B09600.0;20405 B09600.1;20632 B09600.2;20649 B09600.3;20799 B09600.4;23946 B09600.5;24077 B09600.6;24090 B09600.7;24125 B09600.8;29961 B09600.9;30181 B09600.10;30215 B09600.11;30285 B09600.12;34441 B09600.13;34554 B09600.14;34577 B09600.15;34666 B09600.16;29977 B09600.17;30200 B09600.18;30226 B09600.19;30294 B09600.20;34448 B09600.21;34562 B09600.22;34582 B09600.23;34673 B09600.24;36439 B09600.25;36553 B09600.26;36574 B09600.27;36664 B09600.28;36708 B09600.29;36740 B09600.30;36753 B09600.31;36773 B09600.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1628997) 67108864, degreeTerms% "08197 1;08200 -1;20405 -1;20632 -1;20649 -1;20799 -1;23946 -1;24077 -1;24090 -1;24125 -1;29961 -1;30181 -1;30215 -1;30285 -1;34441 -1;34554 -1;34577 -1;34666 -1;29977 -1;30200 -1;30226 -1;30294 -1;34448 -1;34562 -1;34582 -1;34673 -1;36439 -1;36553 -1;36574 -1;36664 -1;36708 -1;36740 -1;36753 -1;36773 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08197 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-223773) 8388608, degreeTerms% "08197 1;08199 -1;25339 -1;25538 -1;25570 -1;25605 -1;29961 -2;30181 -2;30215 -2;30285 -2;34441 -1;34554 -1;34577 -1;34666 -1;35487 -1;35558 -1;35571 -1;35629 -1;36439 -2;36553 -2;36574 -2;36664 -2;36708 -1;36740 -1;36753 -1;36773 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08199 B09600.33;25339 B09600.34;25538 B09600.35;25570 B09600.36;25605 B09600.37;29961 B09600.9;30181 B09600.10;30215 B09600.11;30285 B09600.12;29961 B09600.38;30181 B09600.39;30215 B09600.40;30285 B09600.41;34441 B09600.13;34554 B09600.14;34577 B09600.15;34666 B09600.16;35487 B09600.42;35558 B09600.43;35571 B09600.44;35629 B09600.45;36439 B09600.25;36553 B09600.26;36574 B09600.27;36664 B09600.28;36439 B09600.46;36553 B09600.47;36574 B09600.48;36664 B09600.49;36708 B09600.29;36740 B09600.30;36753 B09600.31;36773 B09600.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08197 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1796389) 67108864, degreeTerms% "08197 1;08198 -1;25355 -1;25564 -1;25580 -1;25615 -1;29977 -2;30200 -2;30226 -2;30294 -2;34448 -1;34562 -1;34582 -1;34673 -1;35487 -1;35558 -1;35571 -1;35629 -1;36439 -2;36553 -2;36574 -2;36664 -2;36708 -1;36740 -1;36753 -1;36773 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08198 B09600.33;25355 B09600.50;25564 B09600.51;25580 B09600.52;25615 B09600.53;29977 B09600.17;30200 B09600.18;30226 B09600.19;30294 B09600.20;29977 B09600.54;30200 B09600.55;30226 B09600.56;30294 B09600.57;34448 B09600.21;34562 B09600.22;34582 B09600.23;34673 B09600.24;35487 B09600.42;35558 B09600.43;35571 B09600.44;35629 B09600.45;36439 B09600.25;36553 B09600.26;36574 B09600.27;36664 B09600.28;36439 B09600.46;36553 B09600.47;36574 B09600.48;36664 B09600.49;36708 B09600.29;36740 B09600.30;36753 B09600.31;36773 B09600.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08203 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2347585) 67108864, degreeTerms% "08203 1;08207 -1;17434 -1;17648 -1;20633 -2;20800 -2;24078 -1;24126 -1;25541 -2;25608 -2;30183 -4;30287 -4;34555 -2;34667 -2;35559 -1;35630 -1;36554 -2;36665 -2;36741 -1;36774 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08207 B09600.33;17434 B09600.59;17648 B09600.60;20633 B09600.2;20800 B09600.4;20633 B09600.61;20800 B09600.62;24078 B09600.6;24126 B09600.8;25541 B09600.35;25608 B09600.37;30183 B09600.10;30287 B09600.12;30183 B09600.39;30287 B09600.41;34555 B09600.14;34667 B09600.16;25541 B09600.51;25608 B09600.53;30183 B09600.18;30287 B09600.20;30183 B09600.55;30287 B09600.57;34555 B09600.22;34667 B09600.24;35559 B09600.43;35630 B09600.45;36554 B09600.26;36665 B09600.28;36554 B09600.47;36665 B09600.49;36741 B09600.30;36774 B09600.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08203 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1568777) 67108864, degreeTerms% "08203 1;08206 -1;17449 -1;17648 -1;20650 -2;20800 -2;24091 -1;24126 -1;25572 -2;25608 -2;30217 -4;30287 -4;34578 -2;34667 -2;35572 -1;35630 -1;36575 -2;36665 -2;36754 -1;36774 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08206 B09600.33;17449 B09600.68;17648 B09600.60;20650 B09600.3;20800 B09600.4;20650 B09600.69;20800 B09600.62;24091 B09600.7;24126 B09600.8;25572 B09600.36;25608 B09600.37;30217 B09600.11;30287 B09600.12;30217 B09600.40;30287 B09600.41;34578 B09600.15;34667 B09600.16;25572 B09600.52;25608 B09600.53;30217 B09600.19;30287 B09600.20;30217 B09600.56;30287 B09600.57;34578 B09600.23;34667 B09600.24;35572 B09600.44;35630 B09600.45;36575 B09600.27;36665 B09600.28;36575 B09600.48;36665 B09600.49;36754 B09600.31;36774 B09600.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08203 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1793771) 67108864, degreeTerms% "08203 1;08205 -1;20406 -1;20633 -1;20650 -1;20800 -1;23947 -1;24078 -1;24091 -1;24126 -1;29963 -2;30183 -2;30217 -2;30287 -2;34442 -2;34555 -2;34578 -2;34667 -2;36440 -1;36554 -1;36575 -1;36665 -1;36709 -1;36741 -1;36754 -1;36774 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08205 B09600.0;20406 B09600.1;20633 B09600.2;20650 B09600.3;20800 B09600.4;23947 B09600.5;24078 B09600.6;24091 B09600.7;24126 B09600.8;29963 B09600.9;30183 B09600.10;30217 B09600.11;30287 B09600.12;34442 B09600.13;34555 B09600.14;34578 B09600.15;34667 B09600.16;29963 B09600.17;30183 B09600.18;30217 B09600.19;30287 B09600.20;34442 B09600.21;34555 B09600.22;34578 B09600.23;34667 B09600.24;36440 B09600.25;36554 B09600.26;36575 B09600.27;36665 B09600.28;36709 B09600.29;36741 B09600.30;36754 B09600.31;36774 B09600.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1793771) 67108864, degreeTerms% "08203 1;08205 -1;20406 -1;20633 -1;20650 -1;20800 -1;23947 -1;24078 -1;24091 -1;24126 -1;29963 -2;30183 -2;30217 -2;30287 -2;34442 -2;34555 -2;34578 -2;34667 -2;36440 -1;36554 -1;36575 -1;36665 -1;36709 -1;36741 -1;36754 -1;36774 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08203 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-663985) 67108864, degreeTerms% "08203 1;08204 -1;25341 -1;25541 -1;25572 -1;25608 -1;29963 -2;30183 -2;30217 -2;30287 -2;34442 -1;34555 -1;34578 -1;34667 -1;35488 -1;35559 -1;35572 -1;35630 -1;36440 -2;36554 -2;36575 -2;36665 -2;36709 -1;36741 -1;36754 -1;36774 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08204 B09600.65;25341 B09600.34;25541 B09600.35;25572 B09600.36;25608 B09600.37;29963 B09600.9;30183 B09600.10;30217 B09600.11;30287 B09600.12;29963 B09600.38;30183 B09600.39;30217 B09600.40;30287 B09600.41;34442 B09600.13;34555 B09600.14;34578 B09600.15;34667 B09600.16;35488 B09600.42;35559 B09600.43;35572 B09600.44;35630 B09600.45;36440 B09600.25;36554 B09600.26;36575 B09600.27;36665 B09600.28;36440 B09600.46;36554 B09600.47;36575 B09600.48;36665 B09600.49;36709 B09600.29;36741 B09600.30;36754 B09600.31;36774 B09600.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-663985) 67108864, degreeTerms% "08203 1;08204 -1;25341 -1;25541 -1;25572 -1;25608 -1;29963 -2;30183 -2;30217 -2;30287 -2;34442 -1;34555 -1;34578 -1;34667 -1;35488 -1;35559 -1;35572 -1;35630 -1;36440 -2;36554 -2;36575 -2;36665 -2;36709 -1;36741 -1;36754 -1;36774 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08208 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-748931) 67108864, degreeTerms% "08208 1;08212 -1;17437 -1;17649 -1;20636 -2;20801 -2;24080 -1;24127 -1;25542 -1;25609 -1;30185 -2;30288 -2;34557 -1;34668 -1;25567 -1;25616 -1;30204 -2;30295 -2;34565 -1;34674 -1;35561 -1;35631 -1;36557 -2;36666 -2;36743 -1;36775 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08212 B09600.58;17437 B09600.59;17649 B09600.60;20636 B09600.2;20801 B09600.4;20636 B09600.61;20801 B09600.62;24080 B09600.6;24127 B09600.8;25542 B09600.35;25609 B09600.37;30185 B09600.10;30288 B09600.12;30185 B09600.39;30288 B09600.41;34557 B09600.14;34668 B09600.16;25567 B09600.51;25616 B09600.53;30204 B09600.18;30295 B09600.20;30204 B09600.55;30295 B09600.57;34565 B09600.22;34674 B09600.24;35561 B09600.43;35631 B09600.45;36557 B09600.26;36666 B09600.28;36557 B09600.47;36666 B09600.49;36743 B09600.30;36775 B09600.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09648
end
end

/- ENReplay.Batches.Degree.B0151 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows09664

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08208 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-748931) 67108864, degreeTerms% "08208 1;08212 -1;17437 -1;17649 -1;20636 -2;20801 -2;24080 -1;24127 -1;25542 -1;25609 -1;30185 -2;30288 -2;34557 -1;34668 -1;25567 -1;25616 -1;30204 -2;30295 -2;34565 -1;34674 -1;35561 -1;35631 -1;36557 -2;36666 -2;36743 -1;36775 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08212 B09600.58;17437 B09600.59;17649 B09600.60;20636 B09600.2;20801 B09600.4;20636 B09600.61;20801 B09600.62;24080 B09600.6;24127 B09600.8;25542 B09600.35;25609 B09600.37;30185 B09600.10;30288 B09600.12;30185 B09600.39;30288 B09600.41;34557 B09600.14;34668 B09600.16;25567 B09600.51;25616 B09600.53;30204 B09600.18;30295 B09600.20;30204 B09600.55;30295 B09600.57;34565 B09600.22;34674 B09600.24;35561 B09600.43;35631 B09600.45;36557 B09600.26;36666 B09600.28;36557 B09600.47;36666 B09600.49;36743 B09600.30;36775 B09600.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08208 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-970969) 67108864, degreeTerms% "08208 1;08211 -1;20407 -1;20636 -2;20801 -1;23948 -1;24080 -2;24127 -1;29964 -1;30185 -2;30288 -1;34443 -1;34557 -2;34668 -1;29978 -1;30204 -2;30295 -1;34449 -1;34565 -2;34674 -1;36441 -1;36557 -2;36666 -1;36710 -1;36743 -2;36775 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08211 B09600.0;20407 B09600.1;20636 B09600.2;20636 B09600.3;20801 B09600.4;23948 B09600.5;24080 B09600.6;24080 B09600.7;24127 B09600.8;29964 B09600.9;30185 B09600.10;30185 B09600.11;30288 B09600.12;34443 B09600.13;34557 B09600.14;34557 B09600.15;34668 B09600.16;29978 B09600.17;30204 B09600.18;30204 B09600.19;30295 B09600.20;34449 B09600.21;34565 B09600.22;34565 B09600.23;34674 B09600.24;36441 B09600.25;36557 B09600.26;36557 B09600.27;36666 B09600.28;36710 B09600.29;36743 B09600.30;36743 B09600.31;36775 B09600.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-970969) 67108864, degreeTerms% "08208 1;08211 -1;20407 -1;20636 -2;20801 -1;23948 -1;24080 -2;24127 -1;29964 -1;30185 -2;30288 -1;34443 -1;34557 -2;34668 -1;29978 -1;30204 -2;30295 -1;34449 -1;34565 -2;34674 -1;36441 -1;36557 -2;36666 -1;36710 -1;36743 -2;36775 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08208 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-662153) 67108864, degreeTerms% "08208 1;08210 -1;25342 -1;25542 -2;25609 -1;29964 -2;30185 -4;30288 -2;34443 -1;34557 -2;34668 -1;35489 -1;35561 -2;35631 -1;36441 -2;36557 -4;36666 -2;36710 -1;36743 -2;36775 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08210 B09600.33;25342 B09600.34;25542 B09600.35;25542 B09600.36;25609 B09600.37;29964 B09600.9;30185 B09600.10;30185 B09600.11;30288 B09600.12;29964 B09600.38;30185 B09600.39;30185 B09600.40;30288 B09600.41;34443 B09600.13;34557 B09600.14;34557 B09600.15;34668 B09600.16;35489 B09600.42;35561 B09600.43;35561 B09600.44;35631 B09600.45;36441 B09600.25;36557 B09600.26;36557 B09600.27;36666 B09600.28;36441 B09600.46;36557 B09600.47;36557 B09600.48;36666 B09600.49;36710 B09600.29;36743 B09600.30;36743 B09600.31;36775 B09600.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08208 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1433437) 67108864, degreeTerms% "08208 1;08209 -1;25356 -1;25567 -2;25616 -1;29978 -2;30204 -4;30295 -2;34449 -1;34565 -2;34674 -1;35489 -1;35561 -2;35631 -1;36441 -2;36557 -4;36666 -2;36710 -1;36743 -2;36775 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08209 B09600.33;25356 B09600.50;25567 B09600.51;25567 B09600.52;25616 B09600.53;29978 B09600.17;30204 B09600.18;30204 B09600.19;30295 B09600.20;29978 B09600.54;30204 B09600.55;30204 B09600.56;30295 B09600.57;34449 B09600.21;34565 B09600.22;34565 B09600.23;34674 B09600.24;35489 B09600.42;35561 B09600.43;35561 B09600.44;35631 B09600.45;36441 B09600.25;36557 B09600.26;36557 B09600.27;36666 B09600.28;36441 B09600.46;36557 B09600.47;36557 B09600.48;36666 B09600.49;36710 B09600.29;36743 B09600.30;36743 B09600.31;36775 B09600.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08213 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-352631) 33554432, degreeTerms% "08213 1;08216 -1;17438 -1;17650 -1;20637 -2;20802 -2;24081 -1;24128 -1;25544 -1;25612 -2;30187 -2;30290 -4;34558 -1;34669 -2;25565 -1;30202 -2;34564 -1;35562 -1;35632 -1;36558 -2;36667 -2;36744 -1;36776 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08216 B09600.85;17438 B09600.59;17650 B09600.60;20637 B09600.2;20802 B09600.4;20637 B09600.61;20802 B09600.62;24081 B09600.6;24128 B09600.8;25544 B09600.35;25612 B09600.37;30187 B09600.10;30290 B09600.12;30187 B09600.39;30290 B09600.41;34558 B09600.14;34669 B09600.16;25565 B09600.51;25612 B09600.86;30202 B09600.18;30290 B09600.87;30202 B09600.55;30290 B09600.74;34564 B09600.22;34669 B09600.88;35562 B09600.43;35632 B09600.45;36558 B09600.26;36667 B09600.28;36558 B09600.47;36667 B09600.49;36744 B09600.30;36776 B09600.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08213 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-352631) 33554432, degreeTerms% "08213 1;08216 -1;17438 -1;17650 -1;20637 -2;20802 -2;24081 -1;24128 -1;25565 -1;25612 -2;30202 -2;30290 -4;34564 -1;34669 -2;25544 -1;30187 -2;34558 -1;35562 -1;35632 -1;36558 -2;36667 -2;36744 -1;36776 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08216 B09600.85;17438 B09600.59;17650 B09600.60;20637 B09600.2;20802 B09600.4;20637 B09600.61;20802 B09600.62;24081 B09600.6;24128 B09600.8;25544 B09600.35;25612 B09600.37;30187 B09600.10;30290 B09600.12;30187 B09600.39;30290 B09600.41;34558 B09600.14;34669 B09600.16;25565 B09600.51;25612 B09600.86;30202 B09600.18;30290 B09600.87;30202 B09600.55;30290 B09600.74;34564 B09600.22;34669 B09600.88;35562 B09600.43;35632 B09600.45;36558 B09600.26;36667 B09600.28;36558 B09600.47;36667 B09600.49;36744 B09600.30;36776 B09600.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08213 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-234185) 67108864, degreeTerms% "08213 1;08215 -1;20408 -1;20637 -2;20802 -1;23949 -1;24081 -2;24128 -1;29966 -2;30187 -2;30202 -2;30290 -2;34444 -2;34558 -2;34564 -2;34669 -2;36442 -1;36558 -2;36667 -1;36711 -1;36744 -2;36776 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08215 B09600.0;20408 B09600.1;20637 B09600.2;20637 B09600.89;20802 B09600.4;23949 B09600.5;24081 B09600.6;24081 B09600.90;24128 B09600.8;29966 B09600.9;30187 B09600.10;30202 B09600.11;30290 B09600.12;34444 B09600.13;34558 B09600.14;34564 B09600.15;34669 B09600.16;29966 B09600.91;30202 B09600.18;30187 B09600.19;30290 B09600.87;34444 B09600.92;34564 B09600.22;34558 B09600.23;34669 B09600.88;36442 B09600.25;36558 B09600.26;36558 B09600.93;36667 B09600.28;36711 B09600.29;36744 B09600.30;36744 B09600.94;36776 B09600.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-234185) 67108864, degreeTerms% "08213 1;08215 -1;20408 -1;20637 -2;20802 -1;23949 -1;24081 -2;24128 -1;29966 -2;30187 -2;30202 -2;30290 -2;34444 -2;34558 -2;34564 -2;34669 -2;36442 -1;36558 -2;36667 -1;36711 -1;36744 -2;36776 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08213 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-207929) 16777216, degreeTerms% "08213 1;08214 -1;25344 -1;25544 -1;25565 -1;25612 -1;29966 -2;30187 -2;30202 -2;30290 -2;34444 -1;34558 -1;34564 -1;34669 -1;35490 -1;35562 -2;35632 -1;36442 -2;36558 -4;36667 -2;36711 -1;36744 -2;36776 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08214 B09600.85;25344 B09600.34;25544 B09600.35;25565 B09600.36;25612 B09600.37;29966 B09600.9;30187 B09600.10;30202 B09600.11;30290 B09600.12;29966 B09600.38;30187 B09600.39;30202 B09600.40;30290 B09600.41;34444 B09600.13;34558 B09600.14;34564 B09600.15;34669 B09600.16;35490 B09600.42;35562 B09600.43;35562 B09600.95;35632 B09600.45;36442 B09600.25;36558 B09600.26;36558 B09600.93;36667 B09600.28;36442 B09600.46;36558 B09600.47;36558 B09600.96;36667 B09600.49;36711 B09600.29;36744 B09600.30;36744 B09600.94;36776 B09600.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08213 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-207929) 16777216, degreeTerms% "08213 1;08214 -1;25344 -1;25565 -1;25544 -1;25612 -1;29966 -2;30202 -2;30187 -2;30290 -2;34444 -1;34564 -1;34558 -1;34669 -1;35490 -1;35562 -2;35632 -1;36442 -2;36558 -4;36667 -2;36711 -1;36744 -2;36776 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08214 B09600.85;25344 B09600.34;25544 B09600.35;25565 B09600.36;25612 B09600.37;29966 B09600.9;30187 B09600.10;30202 B09600.11;30290 B09600.12;29966 B09600.38;30187 B09600.39;30202 B09600.40;30290 B09600.41;34444 B09600.13;34558 B09600.14;34564 B09600.15;34669 B09600.16;35490 B09600.42;35562 B09600.43;35562 B09600.95;35632 B09600.45;36442 B09600.25;36558 B09600.26;36558 B09600.93;36667 B09600.28;36442 B09600.46;36558 B09600.47;36558 B09600.96;36667 B09600.49;36711 B09600.29;36744 B09600.30;36744 B09600.94;36776 B09600.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08217 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-370923) 33554432, degreeTerms% "08217 1;08222 -1;17439 -1;17651 -1;20638 -2;20803 -2;24082 -1;24129 -1;25546 -1;25614 -1;30189 -2;30292 -2;34561 -1;34672 -1;25569 -1;25617 -1;30206 -2;30297 -2;34568 -1;34677 -1;35565 -1;35635 -1;36562 -2;36671 -2;36745 -1;36777 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08222 B09600.33;17439 B09600.59;17651 B09600.60;20638 B09600.2;20803 B09600.4;20638 B09600.61;20803 B09600.62;24082 B09600.6;24129 B09600.8;25546 B09600.35;25614 B09600.37;30189 B09600.10;30292 B09600.12;30189 B09600.39;30292 B09600.41;34561 B09600.14;34672 B09600.16;25569 B09600.51;25617 B09600.64;30206 B09600.18;30297 B09600.20;30206 B09600.55;30297 B09600.57;34568 B09600.22;34677 B09600.24;35565 B09600.43;35635 B09600.45;36562 B09600.26;36671 B09600.28;36562 B09600.47;36671 B09600.49;36745 B09600.30;36777 B09600.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08217 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-972241) 67108864, degreeTerms% "08217 1;08221 -1;17450 -1;17651 -1;20651 -2;20803 -2;24092 -1;24129 -1;25574 -1;25614 -1;30219 -2;30292 -2;34581 -1;34672 -1;25582 -1;25617 -1;30228 -2;30297 -2;34585 -1;34677 -1;35575 -1;35635 -1;36579 -2;36671 -2;36757 -1;36777 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08221 B09600.33;17450 B09600.68;17651 B09600.60;20651 B09600.3;20803 B09600.4;20651 B09600.69;20803 B09600.62;24092 B09600.7;24129 B09600.8;25574 B09600.36;25614 B09600.37;30219 B09600.11;30292 B09600.12;30219 B09600.40;30292 B09600.41;34581 B09600.15;34672 B09600.16;25582 B09600.52;25617 B09600.64;30228 B09600.19;30297 B09600.20;30228 B09600.56;30297 B09600.57;34585 B09600.23;34677 B09600.24;35575 B09600.44;35635 B09600.45;36579 B09600.27;36671 B09600.28;36579 B09600.48;36671 B09600.49;36757 B09600.31;36777 B09600.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08217 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-9217) 33554432, degreeTerms% "08217 1;08220 -1;20409 -1;20638 -1;20651 -1;20803 -1;23950 -1;24082 -1;24092 -1;24129 -1;29968 -1;30189 -1;30219 -1;30292 -1;34447 -1;34561 -1;34581 -1;34672 -1;29980 -1;30206 -1;30228 -1;30297 -1;34452 -1;34568 -1;34585 -1;34677 -1;36446 -1;36562 -1;36579 -1;36671 -1;36715 -1;36745 -1;36757 -1;36777 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08220 B09600.0;20409 B09600.1;20638 B09600.2;20651 B09600.3;20803 B09600.4;23950 B09600.5;24082 B09600.6;24092 B09600.7;24129 B09600.8;29968 B09600.9;30189 B09600.10;30219 B09600.11;30292 B09600.12;34447 B09600.13;34561 B09600.14;34581 B09600.15;34672 B09600.16;29980 B09600.17;30206 B09600.18;30228 B09600.19;30297 B09600.20;34452 B09600.21;34568 B09600.22;34585 B09600.23;34677 B09600.24;36446 B09600.25;36562 B09600.26;36579 B09600.27;36671 B09600.28;36715 B09600.29;36745 B09600.30;36757 B09600.31;36777 B09600.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-9217) 33554432, degreeTerms% "08217 1;08220 -1;20409 -1;20638 -1;20651 -1;20803 -1;23950 -1;24082 -1;24092 -1;24129 -1;29968 -1;30189 -1;30219 -1;30292 -1;34447 -1;34561 -1;34581 -1;34672 -1;29980 -1;30206 -1;30228 -1;30297 -1;34452 -1;34568 -1;34585 -1;34677 -1;36446 -1;36562 -1;36579 -1;36671 -1;36715 -1;36745 -1;36757 -1;36777 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08217 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-339989) 67108864, degreeTerms% "08217 1;08219 -1;25346 -1;25546 -1;25574 -1;25614 -1;29968 -2;30189 -2;30219 -2;30292 -2;34447 -1;34561 -1;34581 -1;34672 -1;35493 -1;35565 -1;35575 -1;35635 -1;36446 -2;36562 -2;36579 -2;36671 -2;36715 -1;36745 -1;36757 -1;36777 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08219 B09600.33;25346 B09600.34;25546 B09600.35;25574 B09600.36;25614 B09600.37;29968 B09600.9;30189 B09600.10;30219 B09600.11;30292 B09600.12;29968 B09600.38;30189 B09600.39;30219 B09600.40;30292 B09600.41;34447 B09600.13;34561 B09600.14;34581 B09600.15;34672 B09600.16;35493 B09600.42;35565 B09600.43;35575 B09600.44;35635 B09600.45;36446 B09600.25;36562 B09600.26;36579 B09600.27;36671 B09600.28;36446 B09600.46;36562 B09600.47;36579 B09600.48;36671 B09600.49;36715 B09600.29;36745 B09600.30;36757 B09600.31;36777 B09600.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09664
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09680

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08217 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-368067) 67108864, degreeTerms% "08217 1;08218 -1;25358 -1;25569 -1;25582 -1;25617 -1;29980 -2;30206 -2;30228 -2;30297 -2;34452 -1;34568 -1;34585 -1;34677 -1;35493 -1;35565 -1;35575 -1;35635 -1;36446 -2;36562 -2;36579 -2;36671 -2;36715 -1;36745 -1;36757 -1;36777 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08218 B09600.33;25358 B09600.50;25569 B09600.51;25582 B09600.52;25617 B09600.64;29980 B09600.17;30206 B09600.18;30228 B09600.19;30297 B09600.20;29980 B09600.54;30206 B09600.55;30228 B09600.56;30297 B09600.57;34452 B09600.21;34568 B09600.22;34585 B09600.23;34677 B09600.24;35493 B09600.42;35565 B09600.43;35575 B09600.44;35635 B09600.45;36446 B09600.25;36562 B09600.26;36579 B09600.27;36671 B09600.28;36446 B09600.46;36562 B09600.47;36579 B09600.48;36671 B09600.49;36715 B09600.29;36745 B09600.30;36757 B09600.31;36777 B09600.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08223 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-446443) 67108864, degreeTerms% "08223 1;08226 -1;17451 -1;17652 -1;20653 -2;20804 -2;24094 -1;24130 -1;25585 -2;25618 -2;30233 -4;30300 -4;34592 -2;34684 -2;35579 -1;35639 -1;36586 -2;36678 -2;36758 -1;36778 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08226 B09600.58;17451 B09600.59;17652 B09600.60;20653 B09600.2;20804 B09600.4;20653 B09600.61;20804 B09600.62;24094 B09600.6;24130 B09600.8;25585 B09600.35;25618 B09600.63;30233 B09600.10;30300 B09600.12;30233 B09600.39;30300 B09600.41;34592 B09600.14;34684 B09600.16;25585 B09600.51;25618 B09600.64;30233 B09600.18;30300 B09600.20;30233 B09600.55;30300 B09600.57;34592 B09600.22;34684 B09600.24;35579 B09600.43;35639 B09600.45;36586 B09600.26;36678 B09600.28;36586 B09600.47;36678 B09600.49;36758 B09600.30;36778 B09600.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-446443) 67108864, degreeTerms% "08223 1;08226 -1;17451 -1;17652 -1;20653 -2;20804 -2;24094 -1;24130 -1;25585 -2;25618 -2;30233 -4;30300 -4;34592 -2;34684 -2;35579 -1;35639 -1;36586 -2;36678 -2;36758 -1;36778 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08223 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1160627) 67108864, degreeTerms% "08223 1;08225 -1;20411 -1;20653 -2;20804 -1;23952 -1;24094 -2;24130 -1;29985 -2;30233 -4;30300 -2;34459 -2;34592 -4;34684 -2;36453 -1;36586 -2;36678 -1;36723 -1;36758 -2;36778 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08225 B09600.0;20411 B09600.1;20653 B09600.2;20653 B09600.3;20804 B09600.4;23952 B09600.5;24094 B09600.6;24094 B09600.7;24130 B09600.8;29985 B09600.9;30233 B09600.10;30233 B09600.11;30300 B09600.12;34459 B09600.13;34592 B09600.14;34592 B09600.15;34684 B09600.16;29985 B09600.17;30233 B09600.18;30233 B09600.19;30300 B09600.20;34459 B09600.21;34592 B09600.22;34592 B09600.23;34684 B09600.24;36453 B09600.25;36586 B09600.26;36586 B09600.27;36678 B09600.28;36723 B09600.29;36758 B09600.30;36758 B09600.31;36778 B09600.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1160627) 67108864, degreeTerms% "08223 1;08225 -1;20411 -1;20653 -2;20804 -1;23952 -1;24094 -2;24130 -1;29985 -2;30233 -4;30300 -2;34459 -2;34592 -4;34684 -2;36453 -1;36586 -2;36678 -1;36723 -1;36758 -2;36778 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1023, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08223 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-141429) 33554432, degreeTerms% "08223 1;08224 -1;25361 -1;25585 -2;25618 -1;29985 -2;30233 -4;30300 -2;34459 -1;34592 -2;34684 -1;35497 -1;35579 -2;35639 -1;36453 -2;36586 -4;36678 -2;36723 -1;36758 -2;36778 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08224 B09600.65;25361 B09600.34;25585 B09600.35;25585 B09600.36;25618 B09600.63;29985 B09600.9;30233 B09600.10;30233 B09600.11;30300 B09600.12;29985 B09600.38;30233 B09600.39;30233 B09600.40;30300 B09600.41;34459 B09600.13;34592 B09600.14;34592 B09600.15;34684 B09600.16;35497 B09600.42;35579 B09600.43;35579 B09600.44;35639 B09600.45;36453 B09600.25;36586 B09600.26;36586 B09600.27;36678 B09600.28;36453 B09600.46;36586 B09600.47;36586 B09600.48;36678 B09600.49;36723 B09600.29;36758 B09600.30;36758 B09600.31;36778 B09600.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01023.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-141429) 33554432, degreeTerms% "08223 1;08224 -1;25361 -1;25585 -2;25618 -1;29985 -2;30233 -4;30300 -2;34459 -1;34592 -2;34684 -1;35497 -1;35579 -2;35639 -1;36453 -2;36586 -4;36678 -2;36723 -1;36758 -2;36778 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02718 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (13403) 33554432, degreeTerms% "02718 1;02719 -1;08233 -1;09804 -1;10357 -1;11079 -1;09986 -1;13058 -1;13521 -1;13897 -1;10378 -1;13602 -1;14652 -1;14782 -1;11247 -1;14040 -1;14870 -1;15103 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02719 B09600.97;08233 B09600.98;09804 B09600.99;09986 B09600.100;13058 B09600.101;10357 B09600.102;11079 B09600.103;13521 B09600.104;13897 B09600.105;10378 B09600.106;13602 B09600.107;11247 B09600.108;14040 B09600.109;14652 B09600.110;14782 B09600.111;14870 B09600.112;15103 B09600.113"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02718 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (11193) 524288, degreeTerms% "02718 1;02733 -1;05583 -1;09804 -1;07751 -1;11079 -1;07680 -1;13058 -1;10580 -1;13897 -1;09668 -1;13602 -1;12930 -1;14782 -1;10685 -1;14040 -1;13770 -1;15103 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02733 B09600.97;05583 B09600.114;07680 B09600.115;07751 B09600.116;10580 B09600.117;09668 B09600.118;10685 B09600.119;12930 B09600.120;13770 B09600.121;09804 B09600.99;13058 B09600.101;11079 B09600.103;13897 B09600.105;13602 B09600.107;14040 B09600.109;14782 B09600.111;15103 B09600.113"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02718 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (128713) 33554432, degreeTerms% "02718 1;02724 -1;06364 -1;10357 -1;07751 -1;11079 -1;09733 -1;13521 -1;10580 -1;13897 -1;12567 -1;14652 -1;12930 -1;14782 -1;12986 -1;14870 -1;13770 -1;15103 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02724 B09600.97;06364 B09600.122;07751 B09600.116;09733 B09600.123;10580 B09600.117;12567 B09600.124;12930 B09600.120;12986 B09600.125;13770 B09600.121;10357 B09600.102;11079 B09600.103;13521 B09600.104;13897 B09600.105;14652 B09600.110;14782 B09600.111;14870 B09600.112;15103 B09600.113"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02718 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-18719) 16777216, degreeTerms% "02718 1;02728 -1;05667 -1;09986 -1;07680 -1;13058 -1;09733 -1;13521 -1;10580 -1;13897 -1;07863 -1;11247 -1;10685 -1;14040 -1;12986 -1;14870 -1;13770 -1;15103 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02728 B09600.97;05667 B09600.126;07680 B09600.115;09733 B09600.123;10580 B09600.117;07863 B09600.127;10685 B09600.119;12986 B09600.125;13770 B09600.121;09986 B09600.100;13058 B09600.101;13521 B09600.104;13897 B09600.105;11247 B09600.108;14040 B09600.109;14870 B09600.112;15103 B09600.113"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02718 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-242291) 8388608, degreeTerms% "02718 1;02721 -1;06399 -1;10378 -1;09668 -1;13602 -1;12567 -1;14652 -1;12930 -1;14782 -1;07863 -1;11247 -1;10685 -1;14040 -1;12986 -1;14870 -1;13770 -1;15103 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02721 B09600.97;06399 B09600.128;09668 B09600.118;07863 B09600.127;10685 B09600.119;12567 B09600.124;12930 B09600.120;12986 B09600.125;13770 B09600.121;10378 B09600.106;13602 B09600.107;11247 B09600.108;14040 B09600.109;14652 B09600.110;14782 B09600.111;14870 B09600.112;15103 B09600.113"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08227 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (821171) 67108864, degreeTerms% "08227 1;08233 -1;17679 -1;19053 -1;19098 -1;20823 -1;19062 -1;26027 -1;26171 -1;30324 -1;19107 -1;26161 -1;26282 -1;30519 -1;20830 -1;30332 -1;30540 -1;36825 -1;32057 -1;32210 -1;32614 -1;33161 -1;32262 -1;37015 -1;37061 -1;37177 -1;32639 -1;37071 -1;37230 -1;37366 -1;33224 -1;37184 -1;37373 -1;37477 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08233 B09600.129;17679 B09600.130;19053 B09600.131;19098 B09600.132;20823 B09600.133;19062 B09600.134;26027 B09600.135;26171 B09600.136;30324 B09600.137;19107 B09600.138;26161 B09600.139;26282 B09600.140;30519 B09600.141;20830 B09600.142;30332 B09600.143;30540 B09600.144;36825 B09600.145;32057 B09600.146;32210 B09600.147;32614 B09600.148;33161 B09600.149;32262 B09600.150;37015 B09600.151;37061 B09600.152;37177 B09600.153;32639 B09600.154;37071 B09600.155;37230 B09600.156;37366 B09600.157;33224 B09600.158;37184 B09600.159;37373 B09600.160;37477 B09600.161"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08227 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-393817) 33554432, degreeTerms% "08227 1;08232 -1;18083 -1;19053 -1;20033 -1;20823 -1;24654 -1;26027 -1;28135 -1;30324 -1;25738 -1;26161 -1;30417 -1;30519 -1;28184 -1;30332 -1;36779 -1;36825 -1;27610 -1;32210 -1;29699 -1;33161 -1;34916 -1;37015 -1;37097 -1;37177 -1;37043 -1;37071 -1;37288 -1;37366 -1;37121 -1;37184 -1;37422 -1;37477 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08232 B09600.129;18083 B09600.162;19053 B09600.131;20033 B09600.163;20823 B09600.133;24654 B09600.164;26027 B09600.135;28135 B09600.165;30324 B09600.137;25738 B09600.166;26161 B09600.139;30417 B09600.167;30519 B09600.141;28184 B09600.168;30332 B09600.143;36779 B09600.169;36825 B09600.145;27610 B09600.170;32210 B09600.147;29699 B09600.171;33161 B09600.149;34916 B09600.172;37015 B09600.151;37097 B09600.173;37177 B09600.153;37043 B09600.174;37071 B09600.155;37288 B09600.175;37366 B09600.157;37121 B09600.176;37184 B09600.159;37422 B09600.177;37477 B09600.161"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08227 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-301553) 33554432, degreeTerms% "08227 1;08231 -1;18452 -1;19098 -1;20033 -1;20823 -1;25747 -1;26171 -1;28135 -1;30324 -1;25838 -1;26282 -1;30417 -1;30519 -1;30425 -1;30540 -1;36779 -1;36825 -1;28457 -1;32614 -1;29699 -1;33161 -1;37037 -1;37061 -1;37097 -1;37177 -1;37205 -1;37230 -1;37288 -1;37366 -1;37295 -1;37373 -1;37422 -1;37477 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08231 B09600.129;18452 B09600.178;19098 B09600.132;20033 B09600.163;20823 B09600.133;25747 B09600.179;26171 B09600.136;28135 B09600.165;30324 B09600.137;25838 B09600.180;26282 B09600.140;30417 B09600.167;30519 B09600.141;30425 B09600.181;30540 B09600.144;36779 B09600.169;36825 B09600.145;28457 B09600.182;32614 B09600.148;29699 B09600.171;33161 B09600.149;37037 B09600.183;37061 B09600.152;37097 B09600.173;37177 B09600.153;37205 B09600.184;37230 B09600.156;37288 B09600.175;37366 B09600.157;37295 B09600.185;37373 B09600.160;37422 B09600.177;37477 B09600.161"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08227 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1017501) 67108864, degreeTerms% "08227 1;08230 -1;18109 -1;19062 -1;24654 -1;26027 -1;25747 -1;26171 -1;28135 -1;30324 -1;20061 -1;20830 -1;28184 -1;30332 -1;30425 -1;30540 -1;36779 -1;36825 -1;27634 -1;32262 -1;34916 -1;37015 -1;37037 -1;37061 -1;37097 -1;37177 -1;29751 -1;33224 -1;37121 -1;37184 -1;37295 -1;37373 -1;37422 -1;37477 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08230 B09600.129;18109 B09600.186;19062 B09600.134;24654 B09600.164;26027 B09600.135;25747 B09600.179;26171 B09600.136;28135 B09600.165;30324 B09600.137;20061 B09600.187;20830 B09600.142;28184 B09600.168;30332 B09600.143;30425 B09600.181;30540 B09600.144;36779 B09600.169;36825 B09600.145;27634 B09600.188;32262 B09600.150;34916 B09600.172;37015 B09600.151;37037 B09600.183;37061 B09600.152;37097 B09600.173;37177 B09600.153;29751 B09600.189;33224 B09600.158;37121 B09600.176;37184 B09600.159;37295 B09600.185;37373 B09600.160;37422 B09600.177;37477 B09600.161"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09680
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09696

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08227 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-439483) 67108864, degreeTerms% "08227 1;08229 -1;18457 -1;19107 -1;25738 -1;26161 -1;25838 -1;26282 -1;30417 -1;30519 -1;20061 -1;20830 -1;28184 -1;30332 -1;30425 -1;30540 -1;36779 -1;36825 -1;28477 -1;32639 -1;37043 -1;37071 -1;37205 -1;37230 -1;37288 -1;37366 -1;29751 -1;33224 -1;37121 -1;37184 -1;37295 -1;37373 -1;37422 -1;37477 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08229 B09600.129;18457 B09600.190;19107 B09600.138;25738 B09600.166;26161 B09600.139;25838 B09600.180;26282 B09600.140;30417 B09600.167;30519 B09600.141;20061 B09600.187;20830 B09600.142;28184 B09600.168;30332 B09600.143;30425 B09600.181;30540 B09600.144;36779 B09600.169;36825 B09600.145;28477 B09600.191;32639 B09600.154;37043 B09600.174;37071 B09600.155;37205 B09600.184;37230 B09600.156;37288 B09600.175;37366 B09600.157;29751 B09600.189;33224 B09600.158;37121 B09600.176;37184 B09600.159;37295 B09600.185;37373 B09600.160;37422 B09600.177;37477 B09600.161"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08227 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2542081) 67108864, degreeTerms% "08227 1;08228 -1;25978 -1;32057 -1;27610 -1;32210 -1;28457 -1;32614 -1;29699 -1;33161 -1;27634 -1;32262 -1;34916 -1;37015 -1;37037 -1;37061 -1;37097 -1;37177 -1;28477 -1;32639 -1;37043 -1;37071 -1;37205 -1;37230 -1;37288 -1;37366 -1;29751 -1;33224 -1;37121 -1;37184 -1;37295 -1;37373 -1;37422 -1;37477 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08228 B09600.129;25978 B09600.192;32057 B09600.146;27610 B09600.170;32210 B09600.147;28457 B09600.182;32614 B09600.148;29699 B09600.171;33161 B09600.149;27634 B09600.188;32262 B09600.150;34916 B09600.172;37015 B09600.151;37037 B09600.183;37061 B09600.152;37097 B09600.173;37177 B09600.153;28477 B09600.191;32639 B09600.154;37043 B09600.174;37071 B09600.155;37205 B09600.184;37230 B09600.156;37288 B09600.175;37366 B09600.157;29751 B09600.189;33224 B09600.158;37121 B09600.176;37184 B09600.159;37295 B09600.185;37373 B09600.160;37422 B09600.177;37477 B09600.161"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02739 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2917073) 67108864, degreeTerms% "02739 1;02740 -1;08238 -1;09832 -2;10364 -2;11112 -2;13092 -1;13554 -2;13928 -2;14658 -1;14821 -2;15110 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02740 B09600.97;08238 B09600.98;09832 B09600.99;09832 B09600.100;13092 B09600.101;10364 B09600.193;11112 B09600.103;13554 B09600.104;13928 B09600.105;10364 B09600.106;13554 B09600.194;11112 B09600.108;13928 B09600.109;14658 B09600.195;14821 B09600.111;14821 B09600.196;15110 B09600.113"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02739 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-251983) 33554432, degreeTerms% "02739 1;02746 -1;05604 -1;09832 -1;07777 -1;11112 -1;07693 -1;13092 -1;10601 -2;13928 -2;09701 -1;13554 -1;12942 -1;14821 -1;13777 -1;15110 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02746 B09600.197;05604 B09600.114;07693 B09600.115;07777 B09600.116;10601 B09600.117;09701 B09600.118;10601 B09600.119;12942 B09600.120;13777 B09600.121;09832 B09600.99;13092 B09600.101;11112 B09600.103;13928 B09600.105;13554 B09600.194;13928 B09600.109;14821 B09600.111;15110 B09600.113"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02739 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2091225) 67108864, degreeTerms% "02739 1;02742 -1;06378 -1;10364 -1;07777 -1;11112 -1;09701 -1;13554 -1;10601 -1;13928 -1;12574 -1;14658 -1;12942 -2;14821 -2;13777 -1;15110 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02742 B09600.197;06378 B09600.122;07777 B09600.116;09701 B09600.198;10601 B09600.117;12574 B09600.124;12942 B09600.120;12942 B09600.125;13777 B09600.121;10364 B09600.193;11112 B09600.103;13554 B09600.104;13928 B09600.105;14658 B09600.195;14821 B09600.111;14821 B09600.196;15110 B09600.113"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02739 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-251983) 33554432, degreeTerms% "02739 1;02746 -1;05604 -1;09832 -1;07693 -1;13092 -1;09701 -1;13554 -1;10601 -2;13928 -2;07777 -1;11112 -1;12942 -1;14821 -1;13777 -1;15110 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02746 B09600.197;05604 B09600.114;07693 B09600.115;07777 B09600.116;10601 B09600.117;09701 B09600.118;10601 B09600.119;12942 B09600.120;13777 B09600.121;09832 B09600.99;13092 B09600.101;11112 B09600.103;13928 B09600.105;13554 B09600.194;13928 B09600.109;14821 B09600.111;15110 B09600.113"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02739 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2091225) 67108864, degreeTerms% "02739 1;02742 -1;06378 -1;10364 -1;09701 -1;13554 -1;12574 -1;14658 -1;12942 -2;14821 -2;07777 -1;11112 -1;10601 -1;13928 -1;13777 -1;15110 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02742 B09600.197;06378 B09600.122;07777 B09600.116;09701 B09600.198;10601 B09600.117;12574 B09600.124;12942 B09600.120;12942 B09600.125;13777 B09600.121;10364 B09600.193;11112 B09600.103;13554 B09600.104;13928 B09600.105;14658 B09600.195;14821 B09600.111;14821 B09600.196;15110 B09600.113"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08234 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-248215) 33554432, degreeTerms% "08234 1;08238 -1;17680 -1;19054 -2;19099 -2;20824 -2;26028 -1;26162 -2;30325 -2;26283 -1;30521 -2;36826 -1;32063 -1;32218 -2;32619 -2;33170 -2;37016 -1;37062 -2;37178 -2;37231 -1;37367 -2;37478 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08238 B09600.199;17680 B09600.130;19054 B09600.131;19099 B09600.132;20824 B09600.133;19054 B09600.134;26028 B09600.135;26162 B09600.136;30325 B09600.137;19099 B09600.138;26162 B09600.139;26283 B09600.140;30521 B09600.141;20824 B09600.142;30325 B09600.143;30521 B09600.144;36826 B09600.145;32063 B09600.146;32218 B09600.147;32619 B09600.148;33170 B09600.149;32218 B09600.150;37016 B09600.151;37062 B09600.152;37178 B09600.153;32619 B09600.154;37062 B09600.155;37231 B09600.156;37367 B09600.157;33170 B09600.158;37178 B09600.159;37367 B09600.160;37478 B09600.161"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08234 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-715225) 67108864, degreeTerms% "08234 1;08237 -1;18087 -1;19054 -1;20038 -1;20824 -1;24657 -1;26028 -1;28142 -2;30325 -2;25739 -1;26162 -1;30418 -1;30521 -1;36780 -1;36826 -1;27618 -1;32218 -1;29707 -1;33170 -1;34918 -1;37016 -1;37105 -2;37178 -2;37038 -1;37062 -1;37289 -1;37367 -1;37423 -1;37478 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08237 B09600.199;18087 B09600.162;19054 B09600.131;20038 B09600.163;20824 B09600.133;24657 B09600.164;26028 B09600.135;28142 B09600.165;30325 B09600.137;25739 B09600.166;26162 B09600.139;30418 B09600.167;30521 B09600.141;28142 B09600.168;30325 B09600.143;36780 B09600.169;36826 B09600.145;27618 B09600.170;32218 B09600.147;29707 B09600.171;33170 B09600.149;34918 B09600.172;37016 B09600.151;37105 B09600.173;37178 B09600.153;37038 B09600.174;37062 B09600.155;37289 B09600.175;37367 B09600.157;37105 B09600.200;37178 B09600.159;37423 B09600.177;37478 B09600.161"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08234 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1338919) 33554432, degreeTerms% "08234 1;08236 -1;18453 -1;19099 -1;20038 -1;20824 -1;25739 -1;26162 -1;28142 -1;30325 -1;25839 -1;26283 -1;30418 -2;30521 -2;36780 -1;36826 -1;28462 -1;32619 -1;29707 -1;33170 -1;37038 -1;37062 -1;37105 -1;37178 -1;37206 -1;37231 -1;37289 -2;37367 -2;37423 -1;37478 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08236 B09600.199;18453 B09600.178;19099 B09600.132;20038 B09600.163;20824 B09600.133;25739 B09600.179;26162 B09600.136;28142 B09600.165;30325 B09600.137;25839 B09600.180;26283 B09600.140;30418 B09600.167;30521 B09600.141;30418 B09600.181;30521 B09600.144;36780 B09600.169;36826 B09600.145;28462 B09600.182;32619 B09600.148;29707 B09600.171;33170 B09600.149;37038 B09600.201;37062 B09600.152;37105 B09600.173;37178 B09600.153;37206 B09600.184;37231 B09600.156;37289 B09600.175;37367 B09600.157;37289 B09600.185;37367 B09600.160;37423 B09600.177;37478 B09600.161"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08234 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-715225) 67108864, degreeTerms% "08234 1;08237 -1;18087 -1;19054 -1;24657 -1;26028 -1;25739 -1;26162 -1;28142 -2;30325 -2;20038 -1;20824 -1;30418 -1;30521 -1;36780 -1;36826 -1;27618 -1;32218 -1;34918 -1;37016 -1;37038 -1;37062 -1;37105 -2;37178 -2;29707 -1;33170 -1;37289 -1;37367 -1;37423 -1;37478 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08237 B09600.199;18087 B09600.162;19054 B09600.131;20038 B09600.163;20824 B09600.133;24657 B09600.164;26028 B09600.135;28142 B09600.165;30325 B09600.137;25739 B09600.166;26162 B09600.139;30418 B09600.167;30521 B09600.141;28142 B09600.168;30325 B09600.143;36780 B09600.169;36826 B09600.145;27618 B09600.170;32218 B09600.147;29707 B09600.171;33170 B09600.149;34918 B09600.172;37016 B09600.151;37105 B09600.173;37178 B09600.153;37038 B09600.174;37062 B09600.155;37289 B09600.175;37367 B09600.157;37105 B09600.200;37178 B09600.159;37423 B09600.177;37478 B09600.161"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08234 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1338919) 33554432, degreeTerms% "08234 1;08236 -1;18453 -1;19099 -1;25739 -1;26162 -1;25839 -1;26283 -1;30418 -2;30521 -2;20038 -1;20824 -1;28142 -1;30325 -1;36780 -1;36826 -1;28462 -1;32619 -1;37038 -1;37062 -1;37206 -1;37231 -1;37289 -2;37367 -2;29707 -1;33170 -1;37105 -1;37178 -1;37423 -1;37478 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08236 B09600.199;18453 B09600.178;19099 B09600.132;20038 B09600.163;20824 B09600.133;25739 B09600.179;26162 B09600.136;28142 B09600.165;30325 B09600.137;25839 B09600.180;26283 B09600.140;30418 B09600.167;30521 B09600.141;30418 B09600.181;30521 B09600.144;36780 B09600.169;36826 B09600.145;28462 B09600.182;32619 B09600.148;29707 B09600.171;33170 B09600.149;37038 B09600.201;37062 B09600.152;37105 B09600.173;37178 B09600.153;37206 B09600.184;37231 B09600.156;37289 B09600.175;37367 B09600.157;37289 B09600.185;37367 B09600.160;37423 B09600.177;37478 B09600.161"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08234 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1281177) 33554432, degreeTerms% "08234 1;08235 -1;25979 -1;32063 -1;27618 -2;32218 -2;28462 -2;32619 -2;29707 -2;33170 -2;34918 -1;37016 -1;37038 -2;37062 -2;37105 -2;37178 -2;37206 -1;37231 -1;37289 -2;37367 -2;37423 -1;37478 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08235 B09600.199;25979 B09600.192;32063 B09600.146;27618 B09600.170;32218 B09600.147;28462 B09600.182;32619 B09600.148;29707 B09600.171;33170 B09600.149;27618 B09600.188;32218 B09600.150;34918 B09600.172;37016 B09600.151;37038 B09600.201;37062 B09600.152;37105 B09600.173;37178 B09600.153;28462 B09600.191;32619 B09600.154;37038 B09600.174;37062 B09600.155;37206 B09600.184;37231 B09600.156;37289 B09600.175;37367 B09600.157;29707 B09600.189;33170 B09600.158;37105 B09600.200;37178 B09600.159;37289 B09600.185;37367 B09600.160;37423 B09600.177;37478 B09600.161"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08239 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-223171) 16777216, degreeTerms% "08239 1;08245 -1;17681 -1;19056 -1;19101 -1;20825 -1;19064 -1;26030 -1;26173 -1;30326 -1;19109 -1;26164 -1;26285 -1;30522 -1;20832 -1;30334 -1;30541 -1;36827 -1;32062 -1;32217 -1;32618 -1;33169 -1;32260 -1;37017 -1;37063 -1;37179 -1;32637 -1;37072 -1;37232 -1;37368 -1;33222 -1;37185 -1;37374 -1;37479 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08245 B09600.129;17681 B09600.130;19056 B09600.131;19101 B09600.132;20825 B09600.133;19064 B09600.134;26030 B09600.135;26173 B09600.136;30326 B09600.137;19109 B09600.138;26164 B09600.139;26285 B09600.140;30522 B09600.141;20832 B09600.142;30334 B09600.143;30541 B09600.144;36827 B09600.145;32062 B09600.146;32217 B09600.147;32618 B09600.148;33169 B09600.149;32260 B09600.150;37017 B09600.151;37063 B09600.152;37179 B09600.153;32637 B09600.154;37072 B09600.155;37232 B09600.156;37368 B09600.157;33222 B09600.158;37185 B09600.159;37374 B09600.160;37479 B09600.161"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08239 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-570403) 33554432, degreeTerms% "08239 1;08244 -1;18088 -1;19056 -1;20039 -1;20825 -1;24660 -1;26030 -1;28143 -1;30326 -1;25740 -1;26164 -1;30419 -1;30522 -1;28185 -1;30334 -1;36781 -1;36827 -1;27616 -1;32217 -1;29706 -1;33169 -1;34920 -1;37017 -1;37106 -1;37179 -1;37044 -1;37072 -1;37290 -1;37368 -1;37122 -1;37185 -1;37424 -1;37479 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08244 B09600.129;18088 B09600.162;19056 B09600.131;20039 B09600.163;20825 B09600.133;24660 B09600.164;26030 B09600.135;28143 B09600.165;30326 B09600.137;25740 B09600.166;26164 B09600.139;30419 B09600.167;30522 B09600.141;28185 B09600.168;30334 B09600.143;36781 B09600.169;36827 B09600.145;27616 B09600.170;32217 B09600.147;29706 B09600.171;33169 B09600.149;34920 B09600.172;37017 B09600.151;37106 B09600.173;37179 B09600.153;37044 B09600.174;37072 B09600.155;37290 B09600.175;37368 B09600.157;37122 B09600.176;37185 B09600.159;37424 B09600.177;37479 B09600.161"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08239 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2599653) 67108864, degreeTerms% "08239 1;08243 -1;18454 -1;19101 -1;20039 -1;20825 -1;25748 -1;26173 -1;28143 -1;30326 -1;25840 -1;26285 -1;30419 -1;30522 -1;30426 -1;30541 -1;36781 -1;36827 -1;28460 -1;32618 -1;29706 -1;33169 -1;37039 -1;37063 -1;37106 -1;37179 -1;37207 -1;37232 -1;37290 -1;37368 -1;37296 -1;37374 -1;37424 -1;37479 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08243 B09600.129;18454 B09600.178;19101 B09600.132;20039 B09600.163;20825 B09600.133;25748 B09600.179;26173 B09600.136;28143 B09600.165;30326 B09600.137;25840 B09600.180;26285 B09600.140;30419 B09600.167;30522 B09600.141;30426 B09600.181;30541 B09600.144;36781 B09600.169;36827 B09600.145;28460 B09600.182;32618 B09600.148;29706 B09600.171;33169 B09600.149;37039 B09600.201;37063 B09600.152;37106 B09600.173;37179 B09600.153;37207 B09600.184;37232 B09600.156;37290 B09600.175;37368 B09600.157;37296 B09600.185;37374 B09600.160;37424 B09600.177;37479 B09600.161"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09696
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows09712

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08239 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2170363) 33554432, degreeTerms% "08239 1;08242 -1;18110 -1;19064 -1;24660 -1;26030 -1;25748 -1;26173 -1;28143 -1;30326 -1;20062 -1;20832 -1;28185 -1;30334 -1;30426 -1;30541 -1;36781 -1;36827 -1;27630 -1;32260 -1;34920 -1;37017 -1;37039 -1;37063 -1;37106 -1;37179 -1;29749 -1;33222 -1;37122 -1;37185 -1;37296 -1;37374 -1;37424 -1;37479 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08242 B09600.129;18110 B09600.186;19064 B09600.134;24660 B09600.164;26030 B09600.135;25748 B09600.179;26173 B09600.136;28143 B09600.165;30326 B09600.137;20062 B09600.187;20832 B09600.142;28185 B09600.168;30334 B09600.143;30426 B09600.181;30541 B09600.144;36781 B09600.169;36827 B09600.145;27630 B09600.202;32260 B09600.150;34920 B09600.172;37017 B09600.151;37039 B09600.201;37063 B09600.152;37106 B09600.173;37179 B09600.153;29749 B09600.189;33222 B09600.158;37122 B09600.176;37185 B09600.159;37296 B09600.185;37374 B09600.160;37424 B09600.177;37479 B09600.161"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08239 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2133205) 67108864, degreeTerms% "08239 1;08241 -1;18458 -1;19109 -1;25740 -1;26164 -1;25840 -1;26285 -1;30419 -1;30522 -1;20062 -1;20832 -1;28185 -1;30334 -1;30426 -1;30541 -1;36781 -1;36827 -1;28474 -1;32637 -1;37044 -1;37072 -1;37207 -1;37232 -1;37290 -1;37368 -1;29749 -1;33222 -1;37122 -1;37185 -1;37296 -1;37374 -1;37424 -1;37479 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08241 B09600.129;18458 B09600.190;19109 B09600.138;25740 B09600.166;26164 B09600.139;25840 B09600.180;26285 B09600.140;30419 B09600.167;30522 B09600.141;20062 B09600.187;20832 B09600.142;28185 B09600.168;30334 B09600.143;30426 B09600.181;30541 B09600.144;36781 B09600.169;36827 B09600.145;28474 B09600.191;32637 B09600.154;37044 B09600.174;37072 B09600.155;37207 B09600.184;37232 B09600.156;37290 B09600.175;37368 B09600.157;29749 B09600.189;33222 B09600.158;37122 B09600.176;37185 B09600.159;37296 B09600.185;37374 B09600.160;37424 B09600.177;37479 B09600.161"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08239 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1142243) 33554432, degreeTerms% "08239 1;08240 -1;25962 -1;32062 -1;27616 -1;32217 -1;28460 -1;32618 -1;29706 -1;33169 -1;27630 -1;32260 -1;34920 -1;37017 -1;37039 -1;37063 -1;37106 -1;37179 -1;28474 -1;32637 -1;37044 -1;37072 -1;37207 -1;37232 -1;37290 -1;37368 -1;29749 -1;33222 -1;37122 -1;37185 -1;37296 -1;37374 -1;37424 -1;37479 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08240 B09600.129;25962 B09600.192;32062 B09600.146;27616 B09600.170;32217 B09600.147;28460 B09600.182;32618 B09600.148;29706 B09600.171;33169 B09600.149;27630 B09600.202;32260 B09600.150;34920 B09600.172;37017 B09600.151;37039 B09600.201;37063 B09600.152;37106 B09600.173;37179 B09600.153;28474 B09600.191;32637 B09600.154;37044 B09600.174;37072 B09600.155;37207 B09600.184;37232 B09600.156;37290 B09600.175;37368 B09600.157;29749 B09600.189;33222 B09600.158;37122 B09600.176;37185 B09600.159;37296 B09600.185;37374 B09600.160;37424 B09600.177;37479 B09600.161"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02587 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-339267) 33554432, degreeTerms% "02587 1;02588 -1;08252 -1;09811 -1;10363 -1;11086 -1;09881 -1;13037 -1;13467 -1;13841 -1;10390 -1;13507 -1;14656 -1;14729 -1;11160 -1;13883 -1;14775 -1;15058 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02588 B09600.97;08252 B09600.98;09811 B09600.99;09881 B09600.100;13037 B09600.101;10363 B09600.102;11086 B09600.103;13467 B09600.104;13841 B09600.105;10390 B09600.203;13507 B09600.194;11160 B09600.108;13883 B09600.109;14656 B09600.204;14729 B09600.111;14775 B09600.196;15058 B09600.113"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02587 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (143895) 33554432, degreeTerms% "02587 1;02602 -1;05506 -1;09811 -1;07719 -1;11086 -1;07639 -1;13037 -1;10433 -1;13841 -1;09632 -1;13507 -1;12844 -1;14729 -1;10454 -1;13883 -1;13643 -1;15058 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02602 B09600.97;05506 B09600.114;07639 B09600.115;07719 B09600.116;10433 B09600.117;09632 B09600.205;10454 B09600.119;12844 B09600.120;13643 B09600.121;09811 B09600.99;13037 B09600.101;11086 B09600.103;13841 B09600.105;13507 B09600.194;13883 B09600.109;14729 B09600.111;15058 B09600.113"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02587 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (157381) 16777216, degreeTerms% "02587 1;02593 -1;06343 -1;10363 -1;07719 -1;11086 -1;09646 -1;13467 -1;10433 -1;13841 -1;12529 -1;14656 -1;12844 -1;14729 -1;12856 -1;14775 -1;13643 -1;15058 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02593 B09600.97;06343 B09600.122;07719 B09600.116;09646 B09600.123;10433 B09600.117;12529 B09600.124;12844 B09600.120;12856 B09600.125;13643 B09600.121;10363 B09600.102;11086 B09600.103;13467 B09600.104;13841 B09600.105;14656 B09600.204;14729 B09600.111;14775 B09600.196;15058 B09600.113"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02587 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (1897775) 67108864, degreeTerms% "02587 1;02597 -1;05527 -1;09881 -1;07639 -1;13037 -1;09646 -1;13467 -1;10433 -1;13841 -1;07745 -1;11160 -1;10454 -1;13883 -1;12856 -1;14775 -1;13643 -1;15058 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02597 B09600.97;05527 B09600.126;07639 B09600.115;09646 B09600.123;10433 B09600.117;07745 B09600.127;10454 B09600.119;12856 B09600.125;13643 B09600.121;09881 B09600.100;13037 B09600.101;13467 B09600.104;13841 B09600.105;11160 B09600.108;13883 B09600.109;14775 B09600.196;15058 B09600.113"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02587 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (517023) 67108864, degreeTerms% "02587 1;02590 -1;06357 -1;10390 -1;09632 -1;13507 -1;12529 -1;14656 -1;12844 -1;14729 -1;07745 -1;11160 -1;10454 -1;13883 -1;12856 -1;14775 -1;13643 -1;15058 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02590 B09600.97;06357 B09600.128;09632 B09600.205;07745 B09600.127;10454 B09600.119;12529 B09600.124;12844 B09600.120;12856 B09600.125;13643 B09600.121;10390 B09600.203;13507 B09600.194;11160 B09600.108;13883 B09600.109;14656 B09600.204;14729 B09600.111;14775 B09600.196;15058 B09600.113"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08246 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (142793) 16777216, degreeTerms% "08246 1;08252 -1;17682 -1;19057 -1;19105 -1;20826 -1;19065 -1;26031 -1;26177 -1;30327 -1;19113 -1;26168 -1;26291 -1;30525 -1;20833 -1;30335 -1;30544 -1;36832 -1;32058 -1;32212 -1;32615 -1;33163 -1;32235 -1;37021 -1;37069 -1;37180 -1;32625 -1;37077 -1;37239 -1;37369 -1;33189 -1;37186 -1;37375 -1;37480 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08252 B09600.129;17682 B09600.130;19057 B09600.131;19105 B09600.132;20826 B09600.133;19065 B09600.134;26031 B09600.135;26177 B09600.136;30327 B09600.137;19113 B09600.138;26168 B09600.139;26291 B09600.140;30525 B09600.141;20833 B09600.142;30335 B09600.143;30544 B09600.144;36832 B09600.145;32058 B09600.146;32212 B09600.147;32615 B09600.148;33163 B09600.149;32235 B09600.150;37021 B09600.151;37069 B09600.152;37180 B09600.153;32625 B09600.154;37077 B09600.155;37239 B09600.156;37369 B09600.157;33189 B09600.158;37186 B09600.159;37375 B09600.160;37480 B09600.161"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08246 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1268695) 67108864, degreeTerms% "08246 1;08251 -1;18084 -1;19057 -1;20034 -1;20826 -1;24649 -1;26031 -1;28136 -1;30327 -1;25744 -1;26168 -1;30421 -1;30525 -1;28151 -1;30335 -1;36786 -1;36832 -1;27611 -1;32212 -1;29701 -1;33163 -1;34907 -1;37021 -1;37098 -1;37180 -1;37049 -1;37077 -1;37291 -1;37369 -1;37113 -1;37186 -1;37425 -1;37480 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08251 B09600.129;18084 B09600.162;19057 B09600.131;20034 B09600.163;20826 B09600.133;24649 B09600.164;26031 B09600.135;28136 B09600.165;30327 B09600.137;25744 B09600.166;26168 B09600.139;30421 B09600.167;30525 B09600.141;28151 B09600.168;30335 B09600.143;36786 B09600.169;36832 B09600.145;27611 B09600.170;32212 B09600.147;29701 B09600.171;33163 B09600.149;34907 B09600.172;37021 B09600.151;37098 B09600.173;37180 B09600.153;37049 B09600.206;37077 B09600.155;37291 B09600.175;37369 B09600.157;37113 B09600.200;37186 B09600.159;37425 B09600.177;37480 B09600.161"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08246 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-838825) 33554432, degreeTerms% "08246 1;08250 -1;18455 -1;19105 -1;20034 -1;20826 -1;25752 -1;26177 -1;28136 -1;30327 -1;25846 -1;26291 -1;30421 -1;30525 -1;30428 -1;30544 -1;36786 -1;36832 -1;28458 -1;32615 -1;29701 -1;33163 -1;37038 -1;37069 -1;37098 -1;37180 -1;37214 -1;37239 -1;37291 -1;37369 -1;37297 -1;37375 -1;37425 -1;37480 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08250 B09600.129;18455 B09600.178;19105 B09600.132;20034 B09600.163;20826 B09600.133;25752 B09600.179;26177 B09600.136;28136 B09600.165;30327 B09600.137;25846 B09600.180;26291 B09600.140;30421 B09600.167;30525 B09600.141;30428 B09600.181;30544 B09600.144;36786 B09600.169;36832 B09600.145;28458 B09600.182;32615 B09600.148;29701 B09600.171;33163 B09600.149;37038 B09600.183;37069 B09600.152;37098 B09600.173;37180 B09600.153;37214 B09600.184;37239 B09600.156;37291 B09600.175;37369 B09600.157;37297 B09600.185;37375 B09600.160;37425 B09600.177;37480 B09600.161"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08246 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1705277) 67108864, degreeTerms% "08246 1;08249 -1;18094 -1;19065 -1;24649 -1;26031 -1;25752 -1;26177 -1;28136 -1;30327 -1;20044 -1;20833 -1;28151 -1;30335 -1;30428 -1;30544 -1;36786 -1;36832 -1;27618 -1;32235 -1;34907 -1;37021 -1;37038 -1;37069 -1;37098 -1;37180 -1;29724 -1;33189 -1;37113 -1;37186 -1;37297 -1;37375 -1;37425 -1;37480 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08249 B09600.129;18094 B09600.186;19065 B09600.134;24649 B09600.164;26031 B09600.135;25752 B09600.179;26177 B09600.136;28136 B09600.165;30327 B09600.137;20044 B09600.187;20833 B09600.142;28151 B09600.168;30335 B09600.143;30428 B09600.181;30544 B09600.144;36786 B09600.169;36832 B09600.145;27618 B09600.202;32235 B09600.150;34907 B09600.172;37021 B09600.151;37038 B09600.183;37069 B09600.152;37098 B09600.173;37180 B09600.153;29724 B09600.189;33189 B09600.158;37113 B09600.200;37186 B09600.159;37297 B09600.185;37375 B09600.160;37425 B09600.177;37480 B09600.161"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08246 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2317131) 67108864, degreeTerms% "08246 1;08248 -1;18459 -1;19113 -1;25744 -1;26168 -1;25846 -1;26291 -1;30421 -1;30525 -1;20044 -1;20833 -1;28151 -1;30335 -1;30428 -1;30544 -1;36786 -1;36832 -1;28467 -1;32625 -1;37049 -1;37077 -1;37214 -1;37239 -1;37291 -1;37369 -1;29724 -1;33189 -1;37113 -1;37186 -1;37297 -1;37375 -1;37425 -1;37480 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08248 B09600.129;18459 B09600.190;19113 B09600.138;25744 B09600.166;26168 B09600.139;25846 B09600.180;26291 B09600.140;30421 B09600.167;30525 B09600.141;20044 B09600.187;20833 B09600.142;28151 B09600.168;30335 B09600.143;30428 B09600.181;30544 B09600.144;36786 B09600.169;36832 B09600.145;28467 B09600.191;32625 B09600.154;37049 B09600.206;37077 B09600.155;37214 B09600.184;37239 B09600.156;37291 B09600.175;37369 B09600.157;29724 B09600.189;33189 B09600.158;37113 B09600.200;37186 B09600.159;37297 B09600.185;37375 B09600.160;37425 B09600.177;37480 B09600.161"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1749, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08246 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2443115) 33554432, degreeTerms% "08246 1;08247 -1;25971 -1;32058 -1;27611 -1;32212 -1;28458 -1;32615 -1;29701 -1;33163 -1;27618 -1;32235 -1;34907 -1;37021 -1;37038 -1;37069 -1;37098 -1;37180 -1;28467 -1;32625 -1;37049 -1;37077 -1;37214 -1;37239 -1;37291 -1;37369 -1;29724 -1;33189 -1;37113 -1;37186 -1;37297 -1;37375 -1;37425 -1;37480 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08247 B09600.129;25971 B09600.192;32058 B09600.146;27611 B09600.170;32212 B09600.147;28458 B09600.182;32615 B09600.148;29701 B09600.171;33163 B09600.149;27618 B09600.202;32235 B09600.150;34907 B09600.172;37021 B09600.151;37038 B09600.183;37069 B09600.152;37098 B09600.173;37180 B09600.153;28467 B09600.191;32625 B09600.154;37049 B09600.206;37077 B09600.155;37214 B09600.184;37239 B09600.156;37291 B09600.175;37369 B09600.157;29724 B09600.189;33189 B09600.158;37113 B09600.200;37186 B09600.159;37297 B09600.185;37375 B09600.160;37425 B09600.177;37480 B09600.161"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01749.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02642 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (990407) 67108864, degreeTerms% "02642 1;02643 -1;08259 -1;09818 -1;10370 -1;11092 -1;10000 -1;13071 -1;13528 -1;13903 -1;10298 -1;13501 -1;14662 -1;14789 -1;11220 -1;13994 -1;14863 -1;15077 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02643 B09600.97;08259 B09600.98;09818 B09600.99;10000 B09600.100;13071 B09600.101;10370 B09600.102;11092 B09600.103;13528 B09600.104;13903 B09600.105;10298 B09600.106;13501 B09600.107;11220 B09600.108;13994 B09600.109;14662 B09600.110;14789 B09600.111;14863 B09600.112;15077 B09600.113"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨221, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02642 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (45537) 4194304, degreeTerms% "02642 1;02657 -1;05548 -1;09818 -1;07758 -1;11092 -1;07656 -1;13071 -1;10538 -1;13903 -1;09626 -1;13501 -1;12888 -1;14789 -1;10636 -1;13994 -1;13730 -1;15077 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02657 B09600.97;05548 B09600.114;07656 B09600.115;07758 B09600.116;10538 B09600.117;09626 B09600.118;10636 B09600.119;12888 B09600.120;13730 B09600.121;09818 B09600.99;13071 B09600.101;11092 B09600.103;13903 B09600.105;13501 B09600.107;13994 B09600.109;14789 B09600.111;15077 B09600.113"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00221.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09712
end
end
