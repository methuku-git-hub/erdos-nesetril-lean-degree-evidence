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

@[expose] public section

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
