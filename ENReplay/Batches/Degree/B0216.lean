module
meta import ENReplay.KernelRfl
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
public import EN.Certificate.ReplayCompact.Counts6Part008
public import EN.Certificate.ReplayDegreeMaskMoves.Rows13824
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P022
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P066
public import ENReplay.Keys.P069
public import ENReplay.Keys.P070
public import ENReplay.Keys.P071
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import ENReplay.Keys.P005
public import ENReplay.Keys.P010
public import ENReplay.Keys.P012
public import ENReplay.Keys.P014
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P042
public import ENReplay.Keys.P047
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P057
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import ENReplay.Keys.P002
public import ENReplay.Keys.P007
public import ENReplay.Keys.P008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P016
public import ENReplay.Keys.P020
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import ENReplay.Keys.P072
public import ENReplay.Keys.P043
public import ENReplay.Keys.P067

@[expose] public section

/- ENReplay.Batches.Degree.B0216 -/
section
/- ENReplay.Batches.Degree.B0216 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows13824

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11837 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-12921) 4194304, degreeTerms% "11837 1;11839 -1;21044 -1;21444 -1;21480 -1;21538 -1;36037 -3;36516 -3;36591 -3;36725 -3;42957 -3;43194 -3;43273 -3;43437 -3;43550 -1;43573 -1;43603 -1;43618 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11839 B13824.0;21044 B13824.1;21444 B13824.2;21480 B13824.3;21538 B13824.4;36037 B13824.5;36516 B13824.6;36591 B13824.7;36725 B13824.8;36037 B13824.9;36516 B13824.10;36591 B13824.11;36725 B13824.12;42957 B13824.13;43194 B13824.14;43273 B13824.15;43437 B13824.16;36037 B13824.17;36516 B13824.18;36591 B13824.19;36725 B13824.20;42957 B13824.21;43194 B13824.22;43273 B13824.23;43437 B13824.24;42957 B13824.25;43194 B13824.26;43273 B13824.27;43437 B13824.28;43550 B13824.29;43573 B13824.30;43603 B13824.31;43618 B13824.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-12921) 4194304, degreeTerms% "11837 1;11839 -1;21044 -1;21444 -1;21480 -1;21538 -1;36037 -3;36516 -3;36591 -3;36725 -3;42957 -3;43194 -3;43273 -3;43437 -3;43550 -1;43573 -1;43603 -1;43618 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11837 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (164019) 67108864, degreeTerms% "11837 1;11838 -1;35641 -1;35826 -1;36037 -2;36516 -2;36591 -1;36725 -1;40579 -2;42873 -2;42957 -4;43194 -4;43273 -2;43437 -2;43386 -1;43519 -1;43550 -2;43573 -2;43603 -1;43618 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11838 B13824.33;35641 B13824.34;35826 B13824.35;36037 B13824.5;36516 B13824.6;36037 B13824.36;36516 B13824.37;36591 B13824.7;36725 B13824.8;40579 B13824.38;42873 B13824.39;42957 B13824.13;43194 B13824.14;42957 B13824.40;43194 B13824.41;43273 B13824.15;43437 B13824.16;40579 B13824.42;42873 B13824.43;42957 B13824.21;43194 B13824.22;42957 B13824.44;43194 B13824.45;43273 B13824.23;43437 B13824.24;43386 B13824.46;43519 B13824.47;43550 B13824.29;43573 B13824.30;43550 B13824.48;43573 B13824.49;43603 B13824.31;43618 B13824.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (164019) 67108864, degreeTerms% "11837 1;11838 -1;35641 -1;35826 -1;36037 -2;36516 -2;36591 -1;36725 -1;40579 -2;42873 -2;42957 -4;43194 -4;43273 -2;43437 -2;43386 -1;43519 -1;43550 -2;43573 -2;43603 -1;43618 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def row4 : WeightedRow := ⟨mkRat (164019) 67108864, degreeTerms% "11837 1;11838 -1;35641 -1;35826 -1;36037 -2;36516 -2;36591 -1;36725 -1;40579 -2;42873 -2;42957 -4;43194 -4;43273 -2;43437 -2;43386 -1;43519 -1;43550 -2;43573 -2;43603 -1;43618 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11841 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1616731) 67108864, degreeTerms% "11841 1;11846 -1;20916 -1;21445 -1;21451 -1;21539 -1;35827 -1;36517 -1;36527 -1;36726 -1;35829 -2;36519 -2;36529 -2;36727 -2;42875 -2;43196 -2;43206 -2;43439 -2;42876 -1;43197 -1;43207 -1;43440 -1;43520 -1;43574 -1;43580 -1;43619 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11846 B13824.50;20916 B13824.51;21445 B13824.2;21451 B13824.52;21539 B13824.4;35827 B13824.35;36517 B13824.6;36527 B13824.37;36726 B13824.8;35829 B13824.53;36519 B13824.10;36529 B13824.54;36727 B13824.12;42875 B13824.39;43196 B13824.14;43206 B13824.41;43439 B13824.16;35829 B13824.55;36519 B13824.18;36529 B13824.56;36727 B13824.20;42875 B13824.43;43196 B13824.22;43206 B13824.45;43439 B13824.24;42876 B13824.57;43197 B13824.26;43207 B13824.58;43440 B13824.28;43520 B13824.59;43574 B13824.30;43580 B13824.49;43619 B13824.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11841 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-890621) 67108864, degreeTerms% "11841 1;11845 -1;21045 -1;21445 -1;21483 -1;21539 -1;36038 -1;36517 -1;36595 -1;36726 -1;36039 -2;36519 -2;36596 -2;36727 -2;42958 -2;43196 -2;43277 -2;43439 -2;42959 -1;43197 -1;43278 -1;43440 -1;43551 -1;43574 -1;43604 -1;43619 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11845 B13824.50;21045 B13824.1;21445 B13824.2;21483 B13824.3;21539 B13824.4;36038 B13824.5;36517 B13824.6;36595 B13824.7;36726 B13824.8;36039 B13824.9;36519 B13824.10;36596 B13824.11;36727 B13824.12;42958 B13824.13;43196 B13824.14;43277 B13824.15;43439 B13824.16;36039 B13824.17;36519 B13824.18;36596 B13824.19;36727 B13824.20;42958 B13824.21;43196 B13824.22;43277 B13824.23;43439 B13824.24;42959 B13824.25;43197 B13824.26;43278 B13824.27;43440 B13824.28;43551 B13824.29;43574 B13824.30;43604 B13824.31;43619 B13824.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11841 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-11673) 1048576, degreeTerms% "11841 1;11844 -1;21060 -1;21451 -1;21483 -1;21539 -1;36071 -1;36527 -1;36595 -1;36726 -1;36072 -2;36529 -2;36596 -2;36727 -2;42992 -2;43206 -2;43277 -2;43439 -2;42993 -1;43207 -1;43278 -1;43440 -1;43554 -1;43580 -1;43604 -1;43619 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11844 B13824.50;21060 B13824.60;21451 B13824.52;21483 B13824.3;21539 B13824.4;36071 B13824.36;36527 B13824.37;36595 B13824.7;36726 B13824.8;36072 B13824.61;36529 B13824.54;36596 B13824.11;36727 B13824.12;42992 B13824.40;43206 B13824.41;43277 B13824.15;43439 B13824.16;36072 B13824.62;36529 B13824.56;36596 B13824.19;36727 B13824.20;42992 B13824.44;43206 B13824.45;43277 B13824.23;43439 B13824.24;42993 B13824.63;43207 B13824.58;43278 B13824.27;43440 B13824.28;43554 B13824.48;43580 B13824.49;43604 B13824.31;43619 B13824.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11841 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1123421) 67108864, degreeTerms% "11841 1;11843 -1;35642 -1;35827 -1;36038 -1;36517 -1;36071 -1;36527 -1;36595 -1;36726 -1;40557 -2;42875 -2;42958 -2;43196 -2;42992 -2;43206 -2;43277 -2;43439 -2;43373 -1;43520 -1;43551 -1;43574 -1;43554 -1;43580 -1;43604 -1;43619 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11843 B13824.50;35642 B13824.34;35827 B13824.35;36038 B13824.5;36517 B13824.6;36071 B13824.36;36527 B13824.37;36595 B13824.7;36726 B13824.8;40557 B13824.38;42875 B13824.39;42958 B13824.13;43196 B13824.14;42992 B13824.40;43206 B13824.41;43277 B13824.15;43439 B13824.16;40557 B13824.42;42875 B13824.43;42958 B13824.21;43196 B13824.22;42992 B13824.44;43206 B13824.45;43277 B13824.23;43439 B13824.24;43373 B13824.46;43520 B13824.59;43551 B13824.29;43574 B13824.30;43554 B13824.48;43580 B13824.49;43604 B13824.31;43619 B13824.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11841 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-244343) 33554432, degreeTerms% "11841 1;11842 -1;35643 -1;35829 -1;36039 -1;36519 -1;36072 -1;36529 -1;36596 -1;36727 -1;40557 -1;42875 -1;42958 -1;43196 -1;42992 -1;43206 -1;43277 -1;43439 -1;40576 -1;42876 -1;42959 -1;43197 -1;42993 -1;43207 -1;43278 -1;43440 -1;43373 -1;43520 -1;43551 -1;43574 -1;43554 -1;43580 -1;43604 -1;43619 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11842 B13824.64;35643 B13824.65;35829 B13824.53;36039 B13824.9;36519 B13824.10;36072 B13824.61;36529 B13824.54;36596 B13824.11;36727 B13824.12;40557 B13824.38;42875 B13824.39;42958 B13824.13;43196 B13824.14;42992 B13824.40;43206 B13824.41;43277 B13824.15;43439 B13824.16;40576 B13824.66;42876 B13824.57;42959 B13824.25;43197 B13824.26;42993 B13824.63;43207 B13824.58;43278 B13824.27;43440 B13824.28;43373 B13824.46;43520 B13824.59;43551 B13824.29;43574 B13824.30;43554 B13824.48;43580 B13824.49;43604 B13824.31;43619 B13824.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-244343) 33554432, degreeTerms% "11841 1;11842 -1;35643 -1;35829 -1;36039 -1;36519 -1;36072 -1;36529 -1;36596 -1;36727 -1;40557 -1;42875 -1;42958 -1;43196 -1;42992 -1;43206 -1;43277 -1;43439 -1;40576 -1;42876 -1;42959 -1;43197 -1;42993 -1;43207 -1;43278 -1;43440 -1;43373 -1;43520 -1;43551 -1;43574 -1;43554 -1;43580 -1;43604 -1;43619 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11847 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-63373) 33554432, degreeTerms% "11847 1;11852 -1;20918 -1;21447 -1;21455 -1;21540 -1;35830 -1;36520 -1;36533 -1;36728 -1;35831 -2;36522 -2;36534 -2;36729 -2;42877 -2;43199 -2;43211 -2;43442 -2;42878 -1;43200 -1;43212 -1;43443 -1;43521 -1;43576 -1;43583 -1;43623 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11852 B13824.50;20918 B13824.51;21447 B13824.2;21455 B13824.52;21540 B13824.4;35830 B13824.35;36520 B13824.6;36533 B13824.37;36728 B13824.8;35831 B13824.53;36522 B13824.10;36534 B13824.54;36729 B13824.12;42877 B13824.39;43199 B13824.14;43211 B13824.41;43442 B13824.16;35831 B13824.55;36522 B13824.18;36534 B13824.56;36729 B13824.20;42877 B13824.43;43199 B13824.22;43211 B13824.45;43442 B13824.24;42878 B13824.57;43200 B13824.26;43212 B13824.58;43443 B13824.28;43521 B13824.47;43576 B13824.30;43583 B13824.49;43623 B13824.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11847 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (3843) 67108864, degreeTerms% "11847 1;11851 -1;21042 -1;21447 -1;21478 -1;21540 -1;36034 -1;36520 -1;36588 -1;36728 -1;36036 -2;36522 -2;36590 -2;36729 -2;42955 -2;43199 -2;43271 -2;43442 -2;42956 -1;43200 -1;43272 -1;43443 -1;43551 -1;43576 -1;43604 -1;43623 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11851 B13824.50;21042 B13824.1;21447 B13824.2;21478 B13824.3;21540 B13824.4;36034 B13824.5;36520 B13824.6;36588 B13824.7;36728 B13824.8;36036 B13824.9;36522 B13824.10;36590 B13824.11;36729 B13824.12;42955 B13824.13;43199 B13824.14;43271 B13824.15;43442 B13824.16;36036 B13824.17;36522 B13824.18;36590 B13824.19;36729 B13824.20;42955 B13824.21;43199 B13824.22;43271 B13824.23;43442 B13824.24;42956 B13824.25;43200 B13824.26;43272 B13824.27;43443 B13824.28;43551 B13824.67;43576 B13824.30;43604 B13824.68;43623 B13824.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11847 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-217395) 33554432, degreeTerms% "11847 1;11850 -1;21061 -1;21455 -1;21478 -1;21540 -1;36073 -1;36533 -1;36588 -1;36728 -1;36074 -2;36534 -2;36590 -2;36729 -2;42994 -2;43211 -2;43271 -2;43442 -2;42995 -1;43212 -1;43272 -1;43443 -1;43558 -1;43583 -1;43604 -1;43623 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11850 B13824.50;21061 B13824.60;21455 B13824.52;21478 B13824.3;21540 B13824.4;36073 B13824.36;36533 B13824.37;36588 B13824.7;36728 B13824.8;36074 B13824.61;36534 B13824.54;36590 B13824.11;36729 B13824.12;42994 B13824.40;43211 B13824.41;43271 B13824.15;43442 B13824.16;36074 B13824.62;36534 B13824.56;36590 B13824.19;36729 B13824.20;42994 B13824.44;43211 B13824.45;43271 B13824.23;43442 B13824.24;42995 B13824.63;43212 B13824.58;43272 B13824.27;43443 B13824.28;43558 B13824.48;43583 B13824.49;43604 B13824.68;43623 B13824.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11847 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-900917) 67108864, degreeTerms% "11847 1;11849 -1;35644 -1;35830 -1;36034 -1;36520 -1;36073 -1;36533 -1;36588 -1;36728 -1;40566 -2;42877 -2;42955 -2;43199 -2;42994 -2;43211 -2;43271 -2;43442 -2;43380 -1;43521 -1;43551 -1;43576 -1;43558 -1;43583 -1;43604 -1;43623 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11849 B13824.50;35644 B13824.34;35830 B13824.35;36034 B13824.5;36520 B13824.6;36073 B13824.36;36533 B13824.37;36588 B13824.7;36728 B13824.8;40566 B13824.38;42877 B13824.39;42955 B13824.13;43199 B13824.14;42994 B13824.40;43211 B13824.41;43271 B13824.15;43442 B13824.16;40566 B13824.42;42877 B13824.43;42955 B13824.21;43199 B13824.22;42994 B13824.44;43211 B13824.45;43271 B13824.23;43442 B13824.24;43380 B13824.46;43521 B13824.47;43551 B13824.67;43576 B13824.30;43558 B13824.48;43583 B13824.49;43604 B13824.68;43623 B13824.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11847 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1011695) 67108864, degreeTerms% "11847 1;11848 -1;35645 -1;35831 -1;36036 -1;36522 -1;36074 -1;36534 -1;36590 -1;36729 -1;40566 -1;42877 -1;42955 -1;43199 -1;42994 -1;43211 -1;43271 -1;43442 -1;40580 -1;42878 -1;42956 -1;43200 -1;42995 -1;43212 -1;43272 -1;43443 -1;43380 -1;43521 -1;43551 -1;43576 -1;43558 -1;43583 -1;43604 -1;43623 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11848 B13824.64;35645 B13824.65;35831 B13824.53;36036 B13824.9;36522 B13824.10;36074 B13824.61;36534 B13824.54;36590 B13824.11;36729 B13824.12;40566 B13824.38;42877 B13824.39;42955 B13824.13;43199 B13824.14;42994 B13824.40;43211 B13824.41;43271 B13824.15;43442 B13824.16;40580 B13824.66;42878 B13824.57;42956 B13824.25;43200 B13824.26;42995 B13824.63;43212 B13824.58;43272 B13824.27;43443 B13824.28;43380 B13824.46;43521 B13824.47;43551 B13824.67;43576 B13824.30;43558 B13824.48;43583 B13824.49;43604 B13824.68;43623 B13824.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows13824
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13840

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11847 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1011695) 67108864, degreeTerms% "11847 1;11848 -1;35645 -1;35831 -1;36036 -1;36522 -1;36074 -1;36534 -1;36590 -1;36729 -1;40566 -1;42877 -1;42955 -1;43199 -1;42994 -1;43211 -1;43271 -1;43442 -1;40580 -1;42878 -1;42956 -1;43200 -1;42995 -1;43212 -1;43272 -1;43443 -1;43380 -1;43521 -1;43551 -1;43576 -1;43558 -1;43583 -1;43604 -1;43623 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11848 B13824.64;35645 B13824.65;35831 B13824.53;36036 B13824.9;36522 B13824.10;36074 B13824.61;36534 B13824.54;36590 B13824.11;36729 B13824.12;40566 B13824.38;42877 B13824.39;42955 B13824.13;43199 B13824.14;42994 B13824.40;43211 B13824.41;43271 B13824.15;43442 B13824.16;40580 B13824.66;42878 B13824.57;42956 B13824.25;43200 B13824.26;42995 B13824.63;43212 B13824.58;43272 B13824.27;43443 B13824.28;43380 B13824.46;43521 B13824.47;43551 B13824.67;43576 B13824.30;43558 B13824.48;43583 B13824.49;43604 B13824.68;43623 B13824.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11853 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-564691) 33554432, degreeTerms% "11853 1;11858 -1;20919 -1;21449 -1;21453 -1;21541 -1;35832 -1;36523 -1;36530 -1;36730 -1;35833 -2;36524 -2;36532 -2;36731 -2;42879 -2;43201 -2;43209 -2;43445 -2;42880 -1;43202 -1;43210 -1;43446 -1;43522 -1;43578 -1;43582 -1;43624 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11858 B13824.50;20919 B13824.51;21449 B13824.2;21453 B13824.52;21541 B13824.4;35832 B13824.35;36523 B13824.6;36530 B13824.37;36730 B13824.8;35833 B13824.53;36524 B13824.10;36532 B13824.54;36731 B13824.12;42879 B13824.39;43201 B13824.14;43209 B13824.41;43445 B13824.16;35833 B13824.55;36524 B13824.18;36532 B13824.56;36731 B13824.20;42879 B13824.43;43201 B13824.22;43209 B13824.45;43445 B13824.24;42880 B13824.57;43202 B13824.26;43210 B13824.58;43446 B13824.28;43522 B13824.47;43578 B13824.30;43582 B13824.49;43624 B13824.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11853 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1461379) 67108864, degreeTerms% "11853 1;11857 -1;21046 -1;21449 -1;21481 -1;21541 -1;36040 -1;36523 -1;36592 -1;36730 -1;36041 -2;36524 -2;36594 -2;36731 -2;42960 -2;43201 -2;43275 -2;43445 -2;42961 -1;43202 -1;43276 -1;43446 -1;43552 -1;43578 -1;43606 -1;43624 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11857 B13824.50;21046 B13824.1;21449 B13824.2;21481 B13824.3;21541 B13824.4;36040 B13824.5;36523 B13824.6;36592 B13824.7;36730 B13824.8;36041 B13824.9;36524 B13824.10;36594 B13824.11;36731 B13824.12;42960 B13824.13;43201 B13824.14;43275 B13824.15;43445 B13824.16;36041 B13824.17;36524 B13824.18;36594 B13824.19;36731 B13824.20;42960 B13824.21;43201 B13824.22;43275 B13824.23;43445 B13824.24;42961 B13824.25;43202 B13824.26;43276 B13824.27;43446 B13824.28;43552 B13824.67;43578 B13824.30;43606 B13824.68;43624 B13824.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11853 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-845197) 33554432, degreeTerms% "11853 1;11856 -1;21050 -1;21453 -1;21481 -1;21541 -1;36046 -1;36530 -1;36592 -1;36730 -1;36062 -2;36532 -2;36594 -2;36731 -2;42975 -2;43209 -2;43275 -2;43445 -2;42985 -1;43210 -1;43276 -1;43446 -1;43556 -1;43582 -1;43606 -1;43624 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11856 B13824.50;21050 B13824.60;21453 B13824.52;21481 B13824.3;21541 B13824.4;36046 B13824.36;36530 B13824.37;36592 B13824.7;36730 B13824.8;36062 B13824.61;36532 B13824.54;36594 B13824.11;36731 B13824.12;42975 B13824.40;43209 B13824.41;43275 B13824.15;43445 B13824.16;36062 B13824.62;36532 B13824.56;36594 B13824.19;36731 B13824.20;42975 B13824.44;43209 B13824.45;43275 B13824.23;43445 B13824.24;42985 B13824.63;43210 B13824.58;43276 B13824.27;43446 B13824.28;43556 B13824.48;43582 B13824.49;43606 B13824.68;43624 B13824.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11853 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-435153) 16777216, degreeTerms% "11853 1;11855 -1;35646 -1;35832 -1;36040 -1;36523 -1;36046 -1;36530 -1;36592 -1;36730 -1;40567 -2;42879 -2;42960 -2;43201 -2;42975 -2;43209 -2;43275 -2;43445 -2;43381 -1;43522 -1;43552 -1;43578 -1;43556 -1;43582 -1;43606 -1;43624 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11855 B13824.50;35646 B13824.34;35832 B13824.35;36040 B13824.5;36523 B13824.6;36046 B13824.36;36530 B13824.37;36592 B13824.7;36730 B13824.8;40567 B13824.69;42879 B13824.39;42960 B13824.13;43201 B13824.14;42975 B13824.40;43209 B13824.41;43275 B13824.15;43445 B13824.16;40567 B13824.70;42879 B13824.43;42960 B13824.21;43201 B13824.22;42975 B13824.44;43209 B13824.45;43275 B13824.23;43445 B13824.24;43381 B13824.71;43522 B13824.47;43552 B13824.67;43578 B13824.30;43556 B13824.48;43582 B13824.49;43606 B13824.68;43624 B13824.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11853 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1803441) 67108864, degreeTerms% "11853 1;11854 -1;35647 -1;35833 -1;36041 -1;36524 -1;36062 -1;36532 -1;36594 -1;36731 -1;40567 -1;42879 -1;42960 -1;43201 -1;42975 -1;43209 -1;43275 -1;43445 -1;40581 -1;42880 -1;42961 -1;43202 -1;42985 -1;43210 -1;43276 -1;43446 -1;43381 -1;43522 -1;43552 -1;43578 -1;43556 -1;43582 -1;43606 -1;43624 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11854 B13824.64;35647 B13824.65;35833 B13824.53;36041 B13824.9;36524 B13824.10;36062 B13824.61;36532 B13824.54;36594 B13824.11;36731 B13824.12;40567 B13824.69;42879 B13824.39;42960 B13824.13;43201 B13824.14;42975 B13824.40;43209 B13824.41;43275 B13824.15;43445 B13824.16;40581 B13824.66;42880 B13824.57;42961 B13824.25;43202 B13824.26;42985 B13824.63;43210 B13824.58;43276 B13824.27;43446 B13824.28;43381 B13824.71;43522 B13824.47;43552 B13824.67;43578 B13824.30;43556 B13824.48;43582 B13824.49;43606 B13824.68;43624 B13824.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1803441) 67108864, degreeTerms% "11853 1;11854 -1;35647 -1;35833 -1;36041 -1;36524 -1;36062 -1;36532 -1;36594 -1;36731 -1;40567 -1;42879 -1;42960 -1;43201 -1;42975 -1;43209 -1;43275 -1;43445 -1;40581 -1;42880 -1;42961 -1;43202 -1;42985 -1;43210 -1;43276 -1;43446 -1;43381 -1;43522 -1;43552 -1;43578 -1;43556 -1;43582 -1;43606 -1;43624 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11859 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2302885) 67108864, degreeTerms% "11859 1;11863 -1;20920 -1;21456 -2;21542 -1;35835 -1;36536 -2;36733 -1;35846 -2;36553 -4;36740 -2;42872 -2;43223 -4;43455 -2;42882 -1;43235 -2;43464 -1;43518 -1;43584 -2;43625 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11863 B13824.50;20920 B13824.51;21456 B13824.2;21456 B13824.52;21542 B13824.4;35835 B13824.35;36536 B13824.6;36536 B13824.37;36733 B13824.8;35846 B13824.53;36553 B13824.10;36553 B13824.54;36740 B13824.12;42872 B13824.72;43223 B13824.14;43223 B13824.41;43455 B13824.16;35846 B13824.55;36553 B13824.18;36553 B13824.56;36740 B13824.20;42872 B13824.73;43223 B13824.22;43223 B13824.45;43455 B13824.24;42882 B13824.74;43235 B13824.26;43235 B13824.58;43464 B13824.28;43518 B13824.59;43584 B13824.30;43584 B13824.49;43625 B13824.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11859 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1620005) 67108864, degreeTerms% "11859 1;11862 -1;21062 -1;21456 -1;21495 -1;21542 -1;36076 -1;36536 -1;36622 -1;36733 -1;36081 -2;36553 -2;36625 -2;36740 -2;42997 -2;43223 -2;43305 -2;43455 -2;43005 -1;43235 -1;43310 -1;43464 -1;43559 -1;43584 -1;43607 -1;43625 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11862 B13824.0;21062 B13824.1;21456 B13824.2;21495 B13824.3;21542 B13824.4;36076 B13824.5;36536 B13824.6;36622 B13824.7;36733 B13824.8;36081 B13824.9;36553 B13824.10;36625 B13824.11;36740 B13824.12;42997 B13824.13;43223 B13824.14;43305 B13824.15;43455 B13824.16;36081 B13824.17;36553 B13824.18;36625 B13824.19;36740 B13824.20;42997 B13824.21;43223 B13824.22;43305 B13824.23;43455 B13824.24;43005 B13824.25;43235 B13824.26;43310 B13824.27;43464 B13824.28;43559 B13824.29;43584 B13824.30;43607 B13824.31;43625 B13824.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1620005) 67108864, degreeTerms% "11859 1;11862 -1;21062 -1;21456 -1;21495 -1;21542 -1;36076 -1;36536 -1;36622 -1;36733 -1;36081 -2;36553 -2;36625 -2;36740 -2;42997 -2;43223 -2;43305 -2;43455 -2;43005 -1;43235 -1;43310 -1;43464 -1;43559 -1;43584 -1;43607 -1;43625 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11859 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1750903) 67108864, degreeTerms% "11859 1;11861 -1;35649 -1;35835 -1;36076 -2;36536 -2;36622 -1;36733 -1;40550 -2;42872 -2;42997 -4;43223 -4;43305 -2;43455 -2;43367 -1;43518 -1;43559 -2;43584 -2;43607 -1;43625 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11861 B13824.50;35649 B13824.34;35835 B13824.35;36076 B13824.5;36536 B13824.6;36076 B13824.36;36536 B13824.37;36622 B13824.7;36733 B13824.8;40550 B13824.38;42872 B13824.72;42997 B13824.13;43223 B13824.14;42997 B13824.40;43223 B13824.41;43305 B13824.15;43455 B13824.16;40550 B13824.42;42872 B13824.73;42997 B13824.21;43223 B13824.22;42997 B13824.44;43223 B13824.45;43305 B13824.23;43455 B13824.24;43367 B13824.46;43518 B13824.59;43559 B13824.29;43584 B13824.30;43559 B13824.48;43584 B13824.49;43607 B13824.31;43625 B13824.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11859 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-338029) 16777216, degreeTerms% "11859 1;11860 -1;35654 -1;35846 -1;36081 -2;36553 -2;36625 -1;36740 -1;40550 -1;42872 -1;42997 -2;43223 -2;43305 -1;43455 -1;40575 -1;42882 -1;43005 -2;43235 -2;43310 -1;43464 -1;43367 -1;43518 -1;43559 -2;43584 -2;43607 -1;43625 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11860 B13824.64;35654 B13824.65;35846 B13824.53;36081 B13824.9;36553 B13824.10;36081 B13824.61;36553 B13824.54;36625 B13824.11;36740 B13824.12;40550 B13824.38;42872 B13824.72;42997 B13824.13;43223 B13824.14;42997 B13824.40;43223 B13824.41;43305 B13824.15;43455 B13824.16;40575 B13824.66;42882 B13824.74;43005 B13824.25;43235 B13824.26;43005 B13824.63;43235 B13824.58;43310 B13824.27;43464 B13824.28;43367 B13824.46;43518 B13824.59;43559 B13824.29;43584 B13824.30;43559 B13824.48;43584 B13824.49;43607 B13824.31;43625 B13824.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-338029) 16777216, degreeTerms% "11859 1;11860 -1;35654 -1;35846 -1;36081 -2;36553 -2;36625 -1;36740 -1;40550 -1;42872 -1;42997 -2;43223 -2;43305 -1;43455 -1;40575 -1;42882 -1;43005 -2;43235 -2;43310 -1;43464 -1;43367 -1;43518 -1;43559 -2;43584 -2;43607 -1;43625 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11864 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-194665) 16777216, degreeTerms% "11864 1;11868 -1;20921 -1;21457 -2;21543 -1;35837 -2;36538 -4;36735 -2;42873 -1;43224 -2;43456 -1;35847 -1;36554 -2;36741 -1;42874 -2;43225 -4;43457 -2;43519 -1;43585 -2;43626 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11868 B13824.50;20921 B13824.51;21457 B13824.2;21457 B13824.52;21543 B13824.4;35837 B13824.35;36538 B13824.6;36538 B13824.37;36735 B13824.8;35837 B13824.53;36538 B13824.10;36538 B13824.54;36735 B13824.12;42873 B13824.72;43224 B13824.14;43224 B13824.41;43456 B13824.16;35847 B13824.55;36554 B13824.18;36554 B13824.56;36741 B13824.20;42874 B13824.73;43225 B13824.22;43225 B13824.45;43457 B13824.24;42874 B13824.74;43225 B13824.26;43225 B13824.58;43457 B13824.28;43519 B13824.59;43585 B13824.30;43585 B13824.49;43626 B13824.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11864 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1367943) 67108864, degreeTerms% "11864 1;11867 -1;21063 -1;21457 -1;21496 -1;21543 -1;36077 -2;36538 -2;36623 -2;36735 -2;42998 -1;43224 -1;43306 -1;43456 -1;36082 -1;36554 -1;36626 -1;36741 -1;42999 -2;43225 -2;43307 -2;43457 -2;43560 -1;43585 -1;43608 -1;43626 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11867 B13824.0;21063 B13824.1;21457 B13824.2;21496 B13824.3;21543 B13824.4;36077 B13824.5;36538 B13824.6;36623 B13824.7;36735 B13824.8;36077 B13824.9;36538 B13824.10;36623 B13824.11;36735 B13824.12;42998 B13824.13;43224 B13824.14;43306 B13824.15;43456 B13824.16;36082 B13824.17;36554 B13824.18;36626 B13824.19;36741 B13824.20;42999 B13824.21;43225 B13824.22;43307 B13824.23;43457 B13824.24;42999 B13824.25;43225 B13824.26;43307 B13824.27;43457 B13824.28;43560 B13824.29;43585 B13824.30;43608 B13824.31;43626 B13824.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1367943) 67108864, degreeTerms% "11864 1;11867 -1;21063 -1;21457 -1;21496 -1;21543 -1;36077 -2;36538 -2;36623 -2;36735 -2;42998 -1;43224 -1;43306 -1;43456 -1;36082 -1;36554 -1;36626 -1;36741 -1;42999 -2;43225 -2;43307 -2;43457 -2;43560 -1;43585 -1;43608 -1;43626 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows13840
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13856

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11864 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-83813) 4194304, degreeTerms% "11864 1;11866 -1;35650 -1;35837 -1;36077 -2;36538 -2;36623 -1;36735 -1;40553 -1;42873 -1;42998 -2;43224 -2;43306 -1;43456 -1;40556 -1;42874 -1;42999 -2;43225 -2;43307 -1;43457 -1;43370 -1;43519 -1;43560 -2;43585 -2;43608 -1;43626 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11866 B13824.75;35650 B13824.34;35837 B13824.35;36077 B13824.5;36538 B13824.6;36077 B13824.36;36538 B13824.37;36623 B13824.7;36735 B13824.8;40553 B13824.38;42873 B13824.72;42998 B13824.13;43224 B13824.14;42998 B13824.40;43224 B13824.41;43306 B13824.15;43456 B13824.16;40556 B13824.42;42874 B13824.73;42999 B13824.21;43225 B13824.22;42999 B13824.44;43225 B13824.45;43307 B13824.23;43457 B13824.24;43370 B13824.46;43519 B13824.59;43560 B13824.29;43585 B13824.30;43560 B13824.48;43585 B13824.49;43608 B13824.31;43626 B13824.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-83813) 4194304, degreeTerms% "11864 1;11866 -1;35650 -1;35837 -1;36077 -2;36538 -2;36623 -1;36735 -1;40553 -1;42873 -1;42998 -2;43224 -2;43306 -1;43456 -1;40556 -1;42874 -1;42999 -2;43225 -2;43307 -1;43457 -1;43370 -1;43519 -1;43560 -2;43585 -2;43608 -1;43626 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11864 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1864283) 67108864, degreeTerms% "11864 1;11865 -1;35655 -1;35847 -1;36082 -2;36554 -2;36626 -1;36741 -1;40556 -2;42874 -2;42999 -4;43225 -4;43307 -2;43457 -2;43370 -1;43519 -1;43560 -2;43585 -2;43608 -1;43626 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11865 B13824.50;35655 B13824.76;35847 B13824.55;36082 B13824.17;36554 B13824.18;36082 B13824.62;36554 B13824.56;36626 B13824.19;36741 B13824.20;40556 B13824.42;42874 B13824.73;42999 B13824.21;43225 B13824.22;42999 B13824.44;43225 B13824.45;43307 B13824.23;43457 B13824.24;40556 B13824.66;42874 B13824.74;42999 B13824.25;43225 B13824.26;42999 B13824.63;43225 B13824.58;43307 B13824.27;43457 B13824.28;43370 B13824.46;43519 B13824.59;43560 B13824.29;43585 B13824.30;43560 B13824.48;43585 B13824.49;43608 B13824.31;43626 B13824.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11869 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-989169) 33554432, degreeTerms% "11869 1;11874 -1;20923 -1;21459 -1;21462 -1;21544 -1;35838 -1;36539 -1;36542 -1;36736 -1;35849 -2;36557 -2;36560 -2;36743 -2;42877 -2;43227 -2;43230 -2;43459 -2;42886 -1;43238 -1;43240 -1;43467 -1;43521 -1;43587 -1;43589 -1;43629 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11874 B13824.50;20923 B13824.51;21459 B13824.2;21462 B13824.52;21544 B13824.4;35838 B13824.35;36539 B13824.6;36542 B13824.37;36736 B13824.8;35849 B13824.53;36557 B13824.10;36560 B13824.54;36743 B13824.12;42877 B13824.72;43227 B13824.14;43230 B13824.41;43459 B13824.16;35849 B13824.55;36557 B13824.18;36560 B13824.56;36743 B13824.20;42877 B13824.73;43227 B13824.22;43230 B13824.45;43459 B13824.24;42886 B13824.74;43238 B13824.26;43240 B13824.58;43467 B13824.28;43521 B13824.59;43587 B13824.30;43589 B13824.49;43629 B13824.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11869 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1661385) 67108864, degreeTerms% "11869 1;11873 -1;21051 -1;21459 -1;21490 -1;21544 -1;36047 -1;36539 -1;36604 -1;36736 -1;36064 -2;36557 -2;36619 -2;36743 -2;42976 -2;43227 -2;43295 -2;43459 -2;42987 -1;43238 -1;43303 -1;43467 -1;43561 -1;43587 -1;43611 -1;43629 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11873 B13824.50;21051 B13824.1;21459 B13824.2;21490 B13824.3;21544 B13824.4;36047 B13824.5;36539 B13824.6;36604 B13824.7;36736 B13824.8;36064 B13824.9;36557 B13824.10;36619 B13824.11;36743 B13824.12;42976 B13824.13;43227 B13824.14;43295 B13824.15;43459 B13824.16;36064 B13824.17;36557 B13824.18;36619 B13824.19;36743 B13824.20;42976 B13824.21;43227 B13824.22;43295 B13824.23;43459 B13824.24;42987 B13824.25;43238 B13824.26;43303 B13824.27;43467 B13824.28;43561 B13824.29;43587 B13824.30;43611 B13824.68;43629 B13824.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11869 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1696007) 67108864, degreeTerms% "11869 1;11872 -1;21064 -1;21462 -1;21490 -1;21544 -1;36078 -1;36542 -1;36604 -1;36736 -1;36084 -2;36560 -2;36619 -2;36743 -2;43000 -2;43230 -2;43295 -2;43459 -2;43007 -1;43240 -1;43303 -1;43467 -1;43565 -1;43589 -1;43611 -1;43629 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11872 B13824.50;21064 B13824.60;21462 B13824.52;21490 B13824.3;21544 B13824.4;36078 B13824.36;36542 B13824.37;36604 B13824.7;36736 B13824.8;36084 B13824.61;36560 B13824.54;36619 B13824.11;36743 B13824.12;43000 B13824.40;43230 B13824.41;43295 B13824.15;43459 B13824.16;36084 B13824.62;36560 B13824.56;36619 B13824.19;36743 B13824.20;43000 B13824.44;43230 B13824.45;43295 B13824.23;43459 B13824.24;43007 B13824.63;43240 B13824.58;43303 B13824.27;43467 B13824.28;43565 B13824.48;43589 B13824.49;43611 B13824.68;43629 B13824.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11869 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1414943) 67108864, degreeTerms% "11869 1;11871 -1;35651 -1;35838 -1;36047 -1;36539 -1;36078 -1;36542 -1;36604 -1;36736 -1;40551 -2;42877 -2;42976 -2;43227 -2;43000 -2;43230 -2;43295 -2;43459 -2;43368 -1;43521 -1;43561 -1;43587 -1;43565 -1;43589 -1;43611 -1;43629 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11871 B13824.50;35651 B13824.34;35838 B13824.35;36047 B13824.5;36539 B13824.6;36078 B13824.36;36542 B13824.37;36604 B13824.7;36736 B13824.8;40551 B13824.38;42877 B13824.72;42976 B13824.13;43227 B13824.14;43000 B13824.40;43230 B13824.41;43295 B13824.15;43459 B13824.16;40551 B13824.42;42877 B13824.73;42976 B13824.21;43227 B13824.22;43000 B13824.44;43230 B13824.45;43295 B13824.23;43459 B13824.24;43368 B13824.46;43521 B13824.59;43561 B13824.29;43587 B13824.30;43565 B13824.48;43589 B13824.49;43611 B13824.68;43629 B13824.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11869 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1008897) 33554432, degreeTerms% "11869 1;11870 -1;35657 -1;35849 -1;36064 -1;36557 -1;36084 -1;36560 -1;36619 -1;36743 -1;40551 -1;42877 -1;42976 -1;43227 -1;43000 -1;43230 -1;43295 -1;43459 -1;40577 -1;42886 -1;42987 -1;43238 -1;43007 -1;43240 -1;43303 -1;43467 -1;43368 -1;43521 -1;43561 -1;43587 -1;43565 -1;43589 -1;43611 -1;43629 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11870 B13824.64;35657 B13824.65;35849 B13824.53;36064 B13824.9;36557 B13824.10;36084 B13824.61;36560 B13824.54;36619 B13824.11;36743 B13824.12;40551 B13824.38;42877 B13824.72;42976 B13824.13;43227 B13824.14;43000 B13824.40;43230 B13824.41;43295 B13824.15;43459 B13824.16;40577 B13824.66;42886 B13824.74;42987 B13824.25;43238 B13824.26;43007 B13824.63;43240 B13824.58;43303 B13824.27;43467 B13824.28;43368 B13824.46;43521 B13824.59;43561 B13824.29;43587 B13824.30;43565 B13824.48;43589 B13824.49;43611 B13824.68;43629 B13824.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1008897) 33554432, degreeTerms% "11869 1;11870 -1;35657 -1;35849 -1;36064 -1;36557 -1;36084 -1;36560 -1;36619 -1;36743 -1;40551 -1;42877 -1;42976 -1;43227 -1;43000 -1;43230 -1;43295 -1;43459 -1;40577 -1;42886 -1;42987 -1;43238 -1;43007 -1;43240 -1;43303 -1;43467 -1;43368 -1;43521 -1;43561 -1;43587 -1;43565 -1;43589 -1;43611 -1;43629 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11875 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1079239) 33554432, degreeTerms% "11875 1;11881 -1;20924 -1;21460 -1;21463 -1;21545 -1;35839 -1;36541 -1;36543 -1;36738 -1;35848 -1;36555 -1;36559 -1;36742 -1;42879 -1;43228 -1;43231 -1;43460 -1;35850 -1;36558 -1;36561 -1;36744 -1;42881 -1;43229 -1;43232 -1;43461 -1;42884 -1;43237 -1;43239 -1;43466 -1;43522 -1;43588 -1;43590 -1;43630 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11881 B13824.50;20924 B13824.51;21460 B13824.2;21463 B13824.52;21545 B13824.4;35839 B13824.35;36541 B13824.6;36543 B13824.37;36738 B13824.8;35848 B13824.53;36555 B13824.10;36559 B13824.54;36742 B13824.12;42879 B13824.72;43228 B13824.14;43231 B13824.41;43460 B13824.16;35850 B13824.55;36558 B13824.18;36561 B13824.56;36744 B13824.20;42881 B13824.73;43229 B13824.22;43232 B13824.45;43461 B13824.24;42884 B13824.74;43237 B13824.26;43239 B13824.58;43466 B13824.28;43522 B13824.59;43588 B13824.30;43590 B13824.49;43630 B13824.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11875 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-796361) 33554432, degreeTerms% "11875 1;11880 -1;21052 -1;21460 -1;21491 -1;21545 -1;36063 -1;36541 -1;36618 -1;36738 -1;36048 -1;36555 -1;36605 -1;36742 -1;42977 -1;43228 -1;43296 -1;43460 -1;36065 -1;36558 -1;36620 -1;36744 -1;42986 -1;43229 -1;43302 -1;43461 -1;42978 -1;43237 -1;43297 -1;43466 -1;43562 -1;43588 -1;43612 -1;43630 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11880 B13824.50;21052 B13824.77;21460 B13824.2;21491 B13824.78;21545 B13824.4;36063 B13824.5;36541 B13824.6;36618 B13824.7;36738 B13824.8;36048 B13824.9;36555 B13824.10;36605 B13824.11;36742 B13824.12;42977 B13824.79;43228 B13824.14;43296 B13824.80;43460 B13824.16;36065 B13824.81;36558 B13824.18;36620 B13824.82;36744 B13824.20;42986 B13824.21;43229 B13824.22;43302 B13824.23;43461 B13824.24;42978 B13824.25;43237 B13824.26;43297 B13824.27;43466 B13824.28;43562 B13824.29;43588 B13824.30;43612 B13824.83;43630 B13824.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11875 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1600201) 67108864, degreeTerms% "11875 1;11879 -1;21065 -1;21463 -1;21491 -1;21545 -1;36079 -1;36543 -1;36618 -1;36738 -1;36083 -1;36559 -1;36605 -1;36742 -1;43001 -1;43231 -1;43296 -1;43460 -1;36085 -1;36561 -1;36620 -1;36744 -1;43002 -1;43232 -1;43302 -1;43461 -1;43006 -1;43239 -1;43297 -1;43466 -1;43566 -1;43590 -1;43612 -1;43630 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11879 B13824.50;21065 B13824.60;21463 B13824.52;21491 B13824.78;21545 B13824.4;36079 B13824.36;36543 B13824.37;36618 B13824.7;36738 B13824.8;36083 B13824.61;36559 B13824.54;36605 B13824.11;36742 B13824.12;43001 B13824.40;43231 B13824.41;43296 B13824.80;43460 B13824.16;36085 B13824.62;36561 B13824.56;36620 B13824.82;36744 B13824.20;43002 B13824.44;43232 B13824.45;43302 B13824.23;43461 B13824.24;43006 B13824.63;43239 B13824.58;43297 B13824.27;43466 B13824.28;43566 B13824.48;43590 B13824.49;43612 B13824.83;43630 B13824.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11875 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-631681) 33554432, degreeTerms% "11875 1;11878 -1;35652 -1;35839 -1;36063 -1;36541 -1;36079 -1;36543 -1;36618 -1;36738 -1;40554 -1;42879 -1;42977 -1;43228 -1;43001 -1;43231 -1;43296 -1;43460 -1;40558 -1;42881 -1;42986 -1;43229 -1;43002 -1;43232 -1;43302 -1;43461 -1;43371 -1;43522 -1;43562 -1;43588 -1;43566 -1;43590 -1;43612 -1;43630 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11878 B13824.50;35652 B13824.34;35839 B13824.35;36063 B13824.5;36541 B13824.6;36079 B13824.36;36543 B13824.37;36618 B13824.7;36738 B13824.8;40554 B13824.38;42879 B13824.72;42977 B13824.79;43228 B13824.14;43001 B13824.40;43231 B13824.41;43296 B13824.80;43460 B13824.16;40558 B13824.42;42881 B13824.73;42986 B13824.21;43229 B13824.22;43002 B13824.44;43232 B13824.45;43302 B13824.23;43461 B13824.24;43371 B13824.46;43522 B13824.59;43562 B13824.29;43588 B13824.30;43566 B13824.48;43590 B13824.49;43612 B13824.83;43630 B13824.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11875 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-386033) 16777216, degreeTerms% "11875 1;11877 -1;35656 -1;35848 -1;36048 -1;36555 -1;36083 -1;36559 -1;36605 -1;36742 -1;40554 -1;42879 -1;42977 -1;43228 -1;43001 -1;43231 -1;43296 -1;43460 -1;40565 -1;42884 -1;42978 -1;43237 -1;43006 -1;43239 -1;43297 -1;43466 -1;43371 -1;43522 -1;43562 -1;43588 -1;43566 -1;43590 -1;43612 -1;43630 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11877 B13824.50;35656 B13824.65;35848 B13824.53;36048 B13824.9;36555 B13824.10;36083 B13824.61;36559 B13824.54;36605 B13824.11;36742 B13824.12;40554 B13824.38;42879 B13824.72;42977 B13824.79;43228 B13824.14;43001 B13824.40;43231 B13824.41;43296 B13824.80;43460 B13824.16;40565 B13824.66;42884 B13824.74;42978 B13824.25;43237 B13824.26;43006 B13824.63;43239 B13824.58;43297 B13824.27;43466 B13824.28;43371 B13824.46;43522 B13824.59;43562 B13824.29;43588 B13824.30;43566 B13824.48;43590 B13824.49;43612 B13824.83;43630 B13824.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11875 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-797725) 33554432, degreeTerms% "11875 1;11876 -1;35658 -1;35850 -1;36065 -1;36558 -1;36085 -1;36561 -1;36620 -1;36744 -1;40558 -1;42881 -1;42986 -1;43229 -1;43002 -1;43232 -1;43302 -1;43461 -1;40565 -1;42884 -1;42978 -1;43237 -1;43006 -1;43239 -1;43297 -1;43466 -1;43371 -1;43522 -1;43562 -1;43588 -1;43566 -1;43590 -1;43612 -1;43630 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11876 B13824.50;35658 B13824.76;35850 B13824.55;36065 B13824.81;36558 B13824.18;36085 B13824.62;36561 B13824.56;36620 B13824.82;36744 B13824.20;40558 B13824.42;42881 B13824.73;42986 B13824.21;43229 B13824.22;43002 B13824.44;43232 B13824.45;43302 B13824.23;43461 B13824.24;40565 B13824.66;42884 B13824.74;42978 B13824.25;43237 B13824.26;43006 B13824.63;43239 B13824.58;43297 B13824.27;43466 B13824.28;43371 B13824.46;43522 B13824.59;43562 B13824.29;43588 B13824.30;43566 B13824.48;43590 B13824.49;43612 B13824.83;43630 B13824.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11882 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2020069) 67108864, degreeTerms% "11882 1;11887 -1;20927 -1;21468 -1;21475 -1;21546 -1;35852 -1;36563 -1;36580 -1;36746 -1;35857 -2;36574 -2;36583 -2;36753 -2;42887 -2;43248 -2;43260 -2;43476 -2;42892 -1;43256 -1;43265 -1;43484 -1;43523 -1;43594 -1;43600 -1;43631 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11887 B13824.50;20927 B13824.51;21468 B13824.2;21475 B13824.52;21546 B13824.4;35852 B13824.35;36563 B13824.6;36580 B13824.37;36746 B13824.8;35857 B13824.53;36574 B13824.10;36583 B13824.54;36753 B13824.12;42887 B13824.39;43248 B13824.14;43260 B13824.41;43476 B13824.16;35857 B13824.55;36574 B13824.18;36583 B13824.56;36753 B13824.20;42887 B13824.43;43248 B13824.22;43260 B13824.45;43476 B13824.24;42892 B13824.57;43256 B13824.26;43265 B13824.58;43484 B13824.28;43523 B13824.59;43594 B13824.30;43600 B13824.49;43631 B13824.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows13856
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13872

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11882 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-588625) 16777216, degreeTerms% "11882 1;11886 -1;21047 -1;21468 -1;21484 -1;21546 -1;36043 -1;36563 -1;36598 -1;36746 -1;36060 -2;36574 -2;36614 -2;36753 -2;42972 -2;43248 -2;43289 -2;43476 -2;42984 -1;43256 -1;43300 -1;43484 -1;43559 -1;43594 -1;43607 -1;43631 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11886 B13824.50;21047 B13824.1;21468 B13824.2;21484 B13824.3;21546 B13824.4;36043 B13824.5;36563 B13824.6;36598 B13824.7;36746 B13824.8;36060 B13824.9;36574 B13824.10;36614 B13824.11;36753 B13824.12;42972 B13824.13;43248 B13824.14;43289 B13824.15;43476 B13824.16;36060 B13824.17;36574 B13824.18;36614 B13824.19;36753 B13824.20;42972 B13824.21;43248 B13824.22;43289 B13824.23;43476 B13824.24;42984 B13824.25;43256 B13824.26;43300 B13824.27;43484 B13824.28;43559 B13824.67;43594 B13824.30;43607 B13824.68;43631 B13824.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11882 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2714173) 67108864, degreeTerms% "11882 1;11885 -1;21066 -1;21475 -1;21484 -1;21546 -1;36087 -1;36580 -1;36598 -1;36746 -1;36090 -2;36583 -2;36614 -2;36753 -2;43009 -2;43260 -2;43289 -2;43476 -2;43014 -1;43265 -1;43300 -1;43484 -1;43567 -1;43600 -1;43607 -1;43631 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11885 B13824.50;21066 B13824.60;21475 B13824.52;21484 B13824.3;21546 B13824.4;36087 B13824.36;36580 B13824.37;36598 B13824.7;36746 B13824.8;36090 B13824.61;36583 B13824.54;36614 B13824.11;36753 B13824.12;43009 B13824.40;43260 B13824.41;43289 B13824.15;43476 B13824.16;36090 B13824.62;36583 B13824.56;36614 B13824.19;36753 B13824.20;43009 B13824.44;43260 B13824.45;43289 B13824.23;43476 B13824.24;43014 B13824.63;43265 B13824.58;43300 B13824.27;43484 B13824.28;43567 B13824.84;43600 B13824.49;43607 B13824.68;43631 B13824.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11882 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-61765) 2097152, degreeTerms% "11882 1;11884 -1;35660 -1;35852 -1;36043 -1;36563 -1;36087 -1;36580 -1;36598 -1;36746 -1;40559 -2;42887 -2;42972 -2;43248 -2;43009 -2;43260 -2;43289 -2;43476 -2;43374 -1;43523 -1;43559 -1;43594 -1;43567 -1;43600 -1;43607 -1;43631 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11884 B13824.50;35660 B13824.34;35852 B13824.35;36043 B13824.5;36563 B13824.6;36087 B13824.36;36580 B13824.37;36598 B13824.7;36746 B13824.8;40559 B13824.38;42887 B13824.39;42972 B13824.13;43248 B13824.14;43009 B13824.40;43260 B13824.41;43289 B13824.15;43476 B13824.16;40559 B13824.42;42887 B13824.43;42972 B13824.21;43248 B13824.22;43009 B13824.44;43260 B13824.45;43289 B13824.23;43476 B13824.24;43374 B13824.46;43523 B13824.59;43559 B13824.67;43594 B13824.30;43567 B13824.84;43600 B13824.49;43607 B13824.68;43631 B13824.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11882 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1334835) 33554432, degreeTerms% "11882 1;11883 -1;35665 -1;35857 -1;36060 -1;36574 -1;36090 -1;36583 -1;36614 -1;36753 -1;40559 -1;42887 -1;42972 -1;43248 -1;43009 -1;43260 -1;43289 -1;43476 -1;40582 -1;42892 -1;42984 -1;43256 -1;43014 -1;43265 -1;43300 -1;43484 -1;43374 -1;43523 -1;43559 -1;43594 -1;43567 -1;43600 -1;43607 -1;43631 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11883 B13824.64;35665 B13824.65;35857 B13824.53;36060 B13824.9;36574 B13824.10;36090 B13824.61;36583 B13824.54;36614 B13824.11;36753 B13824.12;40559 B13824.38;42887 B13824.39;42972 B13824.13;43248 B13824.14;43009 B13824.40;43260 B13824.41;43289 B13824.15;43476 B13824.16;40582 B13824.66;42892 B13824.57;42984 B13824.25;43256 B13824.26;43014 B13824.63;43265 B13824.58;43300 B13824.27;43484 B13824.28;43374 B13824.46;43523 B13824.59;43559 B13824.67;43594 B13824.30;43567 B13824.84;43600 B13824.49;43607 B13824.68;43631 B13824.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1334835) 33554432, degreeTerms% "11882 1;11883 -1;35665 -1;35857 -1;36060 -1;36574 -1;36090 -1;36583 -1;36614 -1;36753 -1;40559 -1;42887 -1;42972 -1;43248 -1;43009 -1;43260 -1;43289 -1;43476 -1;40582 -1;42892 -1;42984 -1;43256 -1;43014 -1;43265 -1;43300 -1;43484 -1;43374 -1;43523 -1;43559 -1;43594 -1;43567 -1;43600 -1;43607 -1;43631 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11888 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (72055) 67108864, degreeTerms% "11888 1;11893 -1;20928 -1;21469 -1;21476 -1;21547 -1;35853 -2;36565 -2;36581 -2;36748 -2;42888 -1;43249 -1;43261 -1;43477 -1;35858 -1;36575 -1;36584 -1;36754 -1;42889 -2;43250 -2;43262 -2;43478 -2;43524 -1;43595 -1;43601 -1;43632 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11893 B13824.50;20928 B13824.51;21469 B13824.2;21476 B13824.52;21547 B13824.4;35853 B13824.35;36565 B13824.6;36581 B13824.37;36748 B13824.8;35853 B13824.53;36565 B13824.10;36581 B13824.54;36748 B13824.12;42888 B13824.39;43249 B13824.14;43261 B13824.41;43477 B13824.16;35858 B13824.55;36575 B13824.18;36584 B13824.56;36754 B13824.20;42889 B13824.43;43250 B13824.22;43262 B13824.45;43478 B13824.24;42889 B13824.57;43250 B13824.26;43262 B13824.58;43478 B13824.28;43524 B13824.47;43595 B13824.30;43601 B13824.49;43632 B13824.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11888 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (283449) 33554432, degreeTerms% "11888 1;11892 -1;21048 -1;21469 -1;21485 -1;21547 -1;36045 -2;36565 -2;36600 -2;36748 -2;42973 -1;43249 -1;43290 -1;43477 -1;36061 -1;36575 -1;36615 -1;36754 -1;42974 -2;43250 -2;43291 -2;43478 -2;43560 -1;43595 -1;43608 -1;43632 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11892 B13824.50;21048 B13824.1;21469 B13824.2;21485 B13824.3;21547 B13824.4;36045 B13824.5;36565 B13824.6;36600 B13824.7;36748 B13824.8;36045 B13824.9;36565 B13824.10;36600 B13824.11;36748 B13824.12;42973 B13824.13;43249 B13824.14;43290 B13824.15;43477 B13824.16;36061 B13824.17;36575 B13824.18;36615 B13824.19;36754 B13824.20;42974 B13824.21;43250 B13824.22;43291 B13824.23;43478 B13824.24;42974 B13824.25;43250 B13824.26;43291 B13824.27;43478 B13824.28;43560 B13824.67;43595 B13824.30;43608 B13824.68;43632 B13824.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11888 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-748385) 67108864, degreeTerms% "11888 1;11891 -1;21067 -1;21476 -1;21485 -1;21547 -1;36088 -2;36581 -2;36600 -2;36748 -2;43010 -1;43261 -1;43290 -1;43477 -1;36091 -1;36584 -1;36615 -1;36754 -1;43011 -2;43262 -2;43291 -2;43478 -2;43568 -1;43601 -1;43608 -1;43632 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11891 B13824.50;21067 B13824.60;21476 B13824.52;21485 B13824.3;21547 B13824.4;36088 B13824.36;36581 B13824.37;36600 B13824.7;36748 B13824.8;36088 B13824.61;36581 B13824.54;36600 B13824.11;36748 B13824.12;43010 B13824.40;43261 B13824.41;43290 B13824.15;43477 B13824.16;36091 B13824.62;36584 B13824.56;36615 B13824.19;36754 B13824.20;43011 B13824.44;43262 B13824.45;43291 B13824.23;43478 B13824.24;43011 B13824.63;43262 B13824.58;43291 B13824.27;43478 B13824.28;43568 B13824.84;43601 B13824.49;43608 B13824.68;43632 B13824.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11888 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-126613) 67108864, degreeTerms% "11888 1;11890 -1;35661 -1;35853 -1;36045 -1;36565 -1;36088 -1;36581 -1;36600 -1;36748 -1;40562 -1;42888 -1;42973 -1;43249 -1;43010 -1;43261 -1;43290 -1;43477 -1;40568 -1;42889 -1;42974 -1;43250 -1;43011 -1;43262 -1;43291 -1;43478 -1;43377 -1;43524 -1;43560 -1;43595 -1;43568 -1;43601 -1;43608 -1;43632 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11890 B13824.75;35661 B13824.34;35853 B13824.35;36045 B13824.5;36565 B13824.6;36088 B13824.36;36581 B13824.37;36600 B13824.7;36748 B13824.8;40562 B13824.38;42888 B13824.39;42973 B13824.13;43249 B13824.14;43010 B13824.40;43261 B13824.41;43290 B13824.15;43477 B13824.16;40568 B13824.42;42889 B13824.43;42974 B13824.21;43250 B13824.22;43011 B13824.44;43262 B13824.45;43291 B13824.23;43478 B13824.24;43377 B13824.46;43524 B13824.47;43560 B13824.67;43595 B13824.30;43568 B13824.84;43601 B13824.49;43608 B13824.68;43632 B13824.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-126613) 67108864, degreeTerms% "11888 1;11890 -1;35661 -1;35853 -1;36045 -1;36565 -1;36088 -1;36581 -1;36600 -1;36748 -1;40562 -1;42888 -1;42973 -1;43249 -1;43010 -1;43261 -1;43290 -1;43477 -1;40568 -1;42889 -1;42974 -1;43250 -1;43011 -1;43262 -1;43291 -1;43478 -1;43377 -1;43524 -1;43560 -1;43595 -1;43568 -1;43601 -1;43608 -1;43632 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11888 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-358375) 67108864, degreeTerms% "11888 1;11889 -1;35666 -1;35858 -1;36061 -1;36575 -1;36091 -1;36584 -1;36615 -1;36754 -1;40568 -2;42889 -2;42974 -2;43250 -2;43011 -2;43262 -2;43291 -2;43478 -2;43377 -1;43524 -1;43560 -1;43595 -1;43568 -1;43601 -1;43608 -1;43632 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11889 B13824.50;35666 B13824.76;35858 B13824.55;36061 B13824.17;36575 B13824.18;36091 B13824.62;36584 B13824.56;36615 B13824.19;36754 B13824.20;40568 B13824.42;42889 B13824.43;42974 B13824.21;43250 B13824.22;43011 B13824.44;43262 B13824.45;43291 B13824.23;43478 B13824.24;40568 B13824.66;42889 B13824.57;42974 B13824.25;43250 B13824.26;43011 B13824.63;43262 B13824.58;43291 B13824.27;43478 B13824.28;43377 B13824.46;43524 B13824.47;43560 B13824.67;43595 B13824.30;43568 B13824.84;43601 B13824.49;43608 B13824.68;43632 B13824.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11894 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-4382903) 67108864, degreeTerms% "11894 1;11898 -1;20929 -1;21471 -2;21548 -1;35854 -1;36566 -2;36749 -1;35859 -2;36577 -4;36755 -2;42888 -2;43251 -4;43479 -2;42893 -1;43258 -2;43485 -1;43524 -1;43598 -2;43633 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11898 B13824.50;20929 B13824.51;21471 B13824.2;21471 B13824.52;21548 B13824.4;35854 B13824.35;36566 B13824.6;36566 B13824.37;36749 B13824.8;35859 B13824.53;36577 B13824.10;36577 B13824.54;36755 B13824.12;42888 B13824.72;43251 B13824.14;43251 B13824.41;43479 B13824.16;35859 B13824.55;36577 B13824.18;36577 B13824.56;36755 B13824.20;42888 B13824.73;43251 B13824.22;43251 B13824.45;43479 B13824.24;42893 B13824.57;43258 B13824.26;43258 B13824.58;43485 B13824.28;43524 B13824.59;43598 B13824.30;43598 B13824.49;43633 B13824.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11894 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1043643) 33554432, degreeTerms% "11894 1;11897 -1;21053 -1;21471 -1;21487 -1;21548 -1;36049 -1;36566 -1;36601 -1;36749 -1;36067 -2;36577 -2;36616 -2;36755 -2;42979 -2;43251 -2;43292 -2;43479 -2;42989 -1;43258 -1;43301 -1;43485 -1;43563 -1;43598 -1;43609 -1;43633 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11897 B13824.0;21053 B13824.1;21471 B13824.2;21487 B13824.3;21548 B13824.4;36049 B13824.5;36566 B13824.6;36601 B13824.7;36749 B13824.8;36067 B13824.9;36577 B13824.10;36616 B13824.11;36755 B13824.12;42979 B13824.13;43251 B13824.14;43292 B13824.15;43479 B13824.16;36067 B13824.17;36577 B13824.18;36616 B13824.19;36755 B13824.20;42979 B13824.21;43251 B13824.22;43292 B13824.23;43479 B13824.24;42989 B13824.25;43258 B13824.26;43301 B13824.27;43485 B13824.28;43563 B13824.67;43598 B13824.30;43609 B13824.68;43633 B13824.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1043643) 33554432, degreeTerms% "11894 1;11897 -1;21053 -1;21471 -1;21487 -1;21548 -1;36049 -1;36566 -1;36601 -1;36749 -1;36067 -2;36577 -2;36616 -2;36755 -2;42979 -2;43251 -2;43292 -2;43479 -2;42989 -1;43258 -1;43301 -1;43485 -1;43563 -1;43598 -1;43609 -1;43633 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11894 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-386149) 33554432, degreeTerms% "11894 1;11896 -1;35662 -1;35854 -1;36049 -2;36566 -2;36601 -1;36749 -1;40560 -2;42888 -2;42979 -4;43251 -4;43292 -2;43479 -2;43375 -1;43524 -1;43563 -2;43598 -2;43609 -1;43633 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11896 B13824.50;35662 B13824.34;35854 B13824.35;36049 B13824.5;36566 B13824.6;36049 B13824.36;36566 B13824.37;36601 B13824.7;36749 B13824.8;40560 B13824.38;42888 B13824.72;42979 B13824.13;43251 B13824.14;42979 B13824.40;43251 B13824.41;43292 B13824.15;43479 B13824.16;40560 B13824.42;42888 B13824.73;42979 B13824.21;43251 B13824.22;42979 B13824.44;43251 B13824.45;43292 B13824.23;43479 B13824.24;43375 B13824.46;43524 B13824.59;43563 B13824.67;43598 B13824.30;43563 B13824.84;43598 B13824.49;43609 B13824.68;43633 B13824.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11894 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1284911) 67108864, degreeTerms% "11894 1;11895 -1;35667 -1;35859 -1;36067 -2;36577 -2;36616 -1;36755 -1;40560 -1;42888 -1;42979 -2;43251 -2;43292 -1;43479 -1;40583 -1;42893 -1;42989 -2;43258 -2;43301 -1;43485 -1;43375 -1;43524 -1;43563 -2;43598 -2;43609 -1;43633 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11895 B13824.64;35667 B13824.65;35859 B13824.53;36067 B13824.9;36577 B13824.10;36067 B13824.61;36577 B13824.54;36616 B13824.11;36755 B13824.12;40560 B13824.38;42888 B13824.72;42979 B13824.13;43251 B13824.14;42979 B13824.40;43251 B13824.41;43292 B13824.15;43479 B13824.16;40583 B13824.66;42893 B13824.57;42989 B13824.25;43258 B13824.26;42989 B13824.63;43258 B13824.58;43301 B13824.27;43485 B13824.28;43375 B13824.46;43524 B13824.59;43563 B13824.67;43598 B13824.30;43563 B13824.84;43598 B13824.49;43609 B13824.68;43633 B13824.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows13872
end
end

/- ENReplay.Batches.Degree.B0217 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows13888

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11894 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1284911) 67108864, degreeTerms% "11894 1;11895 -1;35667 -1;35859 -1;36067 -2;36577 -2;36616 -1;36755 -1;40560 -1;42888 -1;42979 -2;43251 -2;43292 -1;43479 -1;40583 -1;42893 -1;42989 -2;43258 -2;43301 -1;43485 -1;43375 -1;43524 -1;43563 -2;43598 -2;43609 -1;43633 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11895 B13824.64;35667 B13824.65;35859 B13824.53;36067 B13824.9;36577 B13824.10;36067 B13824.61;36577 B13824.54;36616 B13824.11;36755 B13824.12;40560 B13824.38;42888 B13824.72;42979 B13824.13;43251 B13824.14;42979 B13824.40;43251 B13824.41;43292 B13824.15;43479 B13824.16;40583 B13824.66;42893 B13824.57;42989 B13824.25;43258 B13824.26;42989 B13824.63;43258 B13824.58;43301 B13824.27;43485 B13824.28;43375 B13824.46;43524 B13824.59;43563 B13824.67;43598 B13824.30;43563 B13824.84;43598 B13824.49;43609 B13824.68;43633 B13824.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11899 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-789409) 33554432, degreeTerms% "11899 1;11903 -1;20930 -1;21472 -2;21549 -1;35855 -2;36567 -2;36576 -2;36751 -2;42890 -1;43252 -2;43480 -1;35860 -1;36578 -2;36756 -1;42891 -2;43253 -2;43257 -2;43481 -2;43525 -1;43599 -2;43634 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11903 B13824.50;20930 B13824.51;21472 B13824.2;21472 B13824.85;21549 B13824.4;35855 B13824.35;36567 B13824.6;36576 B13824.37;36751 B13824.8;35855 B13824.86;36576 B13824.10;36567 B13824.54;36751 B13824.87;42890 B13824.39;43252 B13824.14;43252 B13824.88;43480 B13824.16;35860 B13824.55;36578 B13824.18;36578 B13824.89;36756 B13824.20;42891 B13824.43;43253 B13824.22;43257 B13824.45;43481 B13824.24;42891 B13824.90;43257 B13824.26;43253 B13824.58;43481 B13824.91;43525 B13824.59;43599 B13824.30;43599 B13824.92;43634 B13824.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11899 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-990513) 33554432, degreeTerms% "11899 1;11902 -1;21054 -1;21472 -1;21488 -1;21549 -1;36050 -1;36567 -1;36603 -2;36751 -2;36066 -1;36576 -1;42980 -1;43252 -1;43293 -1;43480 -1;36068 -1;36578 -1;36617 -1;36756 -1;42981 -1;43253 -1;43294 -2;43481 -2;42988 -1;43257 -1;43564 -1;43599 -1;43610 -1;43634 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11902 B13824.93;21054 B13824.1;21472 B13824.2;21488 B13824.3;21549 B13824.4;36050 B13824.5;36567 B13824.6;36603 B13824.7;36751 B13824.8;36066 B13824.9;36576 B13824.10;36603 B13824.94;36751 B13824.87;42980 B13824.13;43252 B13824.14;43293 B13824.15;43480 B13824.16;36068 B13824.17;36578 B13824.18;36617 B13824.19;36756 B13824.20;42981 B13824.21;43253 B13824.22;43294 B13824.23;43481 B13824.24;42988 B13824.25;43257 B13824.26;43294 B13824.95;43481 B13824.91;43564 B13824.67;43599 B13824.30;43610 B13824.68;43634 B13824.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11899 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-990513) 33554432, degreeTerms% "11899 1;11902 -1;21054 -1;21472 -1;21488 -1;21549 -1;36066 -1;36576 -1;36603 -2;36751 -2;36050 -1;36567 -1;42980 -1;43252 -1;43293 -1;43480 -1;36068 -1;36578 -1;36617 -1;36756 -1;42988 -1;43257 -1;43294 -2;43481 -2;42981 -1;43253 -1;43564 -1;43599 -1;43610 -1;43634 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11902 B13824.93;21054 B13824.1;21472 B13824.2;21488 B13824.3;21549 B13824.4;36050 B13824.5;36567 B13824.6;36603 B13824.7;36751 B13824.8;36066 B13824.9;36576 B13824.10;36603 B13824.94;36751 B13824.87;42980 B13824.13;43252 B13824.14;43293 B13824.15;43480 B13824.16;36068 B13824.17;36578 B13824.18;36617 B13824.19;36756 B13824.20;42981 B13824.21;43253 B13824.22;43294 B13824.23;43481 B13824.24;42988 B13824.25;43257 B13824.26;43294 B13824.95;43481 B13824.91;43564 B13824.67;43599 B13824.30;43610 B13824.68;43634 B13824.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11899 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-130701) 8388608, degreeTerms% "11899 1;11901 -1;35663 -1;35855 -1;36050 -1;36567 -1;36066 -1;36576 -1;36603 -1;36751 -1;40563 -1;42890 -1;42980 -2;43252 -2;43293 -1;43480 -1;40569 -1;42891 -1;42981 -1;43253 -1;42988 -1;43257 -1;43294 -1;43481 -1;43378 -1;43525 -1;43564 -2;43599 -2;43610 -1;43634 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11901 B13824.93;35663 B13824.34;35855 B13824.35;36050 B13824.5;36567 B13824.6;36066 B13824.36;36576 B13824.37;36603 B13824.7;36751 B13824.8;40563 B13824.38;42890 B13824.39;42980 B13824.13;43252 B13824.14;42980 B13824.96;43252 B13824.88;43293 B13824.15;43480 B13824.16;40569 B13824.42;42891 B13824.43;42981 B13824.21;43253 B13824.22;42988 B13824.44;43257 B13824.45;43294 B13824.23;43481 B13824.24;43378 B13824.46;43525 B13824.59;43564 B13824.67;43599 B13824.30;43564 B13824.97;43599 B13824.92;43610 B13824.68;43634 B13824.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11899 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-130701) 8388608, degreeTerms% "11899 1;11901 -1;35663 -1;35855 -1;36066 -1;36576 -1;36050 -1;36567 -1;36603 -1;36751 -1;40563 -1;42890 -1;42980 -2;43252 -2;43293 -1;43480 -1;40569 -1;42891 -1;42988 -1;43257 -1;42981 -1;43253 -1;43294 -1;43481 -1;43378 -1;43525 -1;43564 -2;43599 -2;43610 -1;43634 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11901 B13824.93;35663 B13824.34;35855 B13824.35;36050 B13824.5;36567 B13824.6;36066 B13824.36;36576 B13824.37;36603 B13824.7;36751 B13824.8;40563 B13824.38;42890 B13824.39;42980 B13824.13;43252 B13824.14;42980 B13824.96;43252 B13824.88;43293 B13824.15;43480 B13824.16;40569 B13824.42;42891 B13824.43;42981 B13824.21;43253 B13824.22;42988 B13824.44;43257 B13824.45;43294 B13824.23;43481 B13824.24;43378 B13824.46;43525 B13824.59;43564 B13824.67;43599 B13824.30;43564 B13824.97;43599 B13824.92;43610 B13824.68;43634 B13824.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4063, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11899 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-379023) 16777216, degreeTerms% "11899 1;11900 -1;35668 -1;35860 -1;36068 -2;36578 -2;36617 -1;36756 -1;40569 -2;42891 -2;42981 -2;43253 -2;42988 -2;43257 -2;43294 -2;43481 -2;43378 -1;43525 -1;43564 -2;43599 -2;43610 -1;43634 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11900 B13824.50;35668 B13824.76;35860 B13824.55;36068 B13824.17;36578 B13824.18;36068 B13824.98;36578 B13824.89;36617 B13824.19;36756 B13824.20;40569 B13824.42;42891 B13824.43;42981 B13824.21;43253 B13824.22;42988 B13824.44;43257 B13824.45;43294 B13824.23;43481 B13824.24;40569 B13824.99;42891 B13824.90;42988 B13824.25;43257 B13824.26;42981 B13824.63;43253 B13824.58;43294 B13824.95;43481 B13824.91;43378 B13824.46;43525 B13824.59;43564 B13824.67;43599 B13824.30;43564 B13824.97;43599 B13824.92;43610 B13824.68;43634 B13824.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04063.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11904 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2550267) 67108864, degreeTerms% "11904 1;11907 -1;21068 -1;21497 -1;21502 -1;21550 -1;36094 -3;36629 -3;36637 -3;36759 -3;43018 -3;43314 -3;43322 -3;43489 -3;43571 -1;43613 -1;43617 -1;43635 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11907 B13824.100;21068 B13824.101;21497 B13824.102;21502 B13824.103;21550 B13824.104;36094 B13824.105;36629 B13824.106;36637 B13824.107;36759 B13824.108;36094 B13824.109;36629 B13824.110;36637 B13824.111;36759 B13824.112;43018 B13824.113;43314 B13824.114;43322 B13824.115;43489 B13824.116;36094 B13824.117;36629 B13824.118;36637 B13824.119;36759 B13824.120;43018 B13824.121;43314 B13824.122;43322 B13824.123;43489 B13824.124;43018 B13824.125;43314 B13824.126;43322 B13824.127;43489 B13824.128;43571 B13824.129;43613 B13824.130;43617 B13824.131;43635 B13824.132"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-2550267) 67108864, degreeTerms% "11904 1;11907 -1;21068 -1;21497 -1;21502 -1;21550 -1;36094 -3;36629 -3;36637 -3;36759 -3;43018 -3;43314 -3;43322 -3;43489 -3;43571 -1;43613 -1;43617 -1;43635 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11904 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-631059) 16777216, degreeTerms% "11904 1;11906 -1;21084 -1;21502 -2;21550 -1;36125 -3;36637 -6;36759 -3;43050 -3;43322 -6;43489 -3;43591 -1;43617 -2;43635 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11906 B13824.133;21084 B13824.134;21502 B13824.103;21502 B13824.135;21550 B13824.104;36125 B13824.136;36637 B13824.107;36637 B13824.137;36759 B13824.108;36125 B13824.138;36637 B13824.111;36637 B13824.139;36759 B13824.112;43050 B13824.140;43322 B13824.115;43322 B13824.141;43489 B13824.116;36125 B13824.142;36637 B13824.119;36637 B13824.143;36759 B13824.120;43050 B13824.144;43322 B13824.123;43322 B13824.145;43489 B13824.124;43050 B13824.146;43322 B13824.127;43322 B13824.147;43489 B13824.128;43591 B13824.148;43617 B13824.131;43617 B13824.149;43635 B13824.132"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11904 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-152221) 8388608, degreeTerms% "11904 1;11905 -1;35863 -1;36094 -2;36629 -1;36125 -1;36637 -2;36759 -1;42895 -2;43018 -4;43314 -2;43050 -2;43322 -4;43489 -2;43526 -1;43571 -2;43613 -1;43591 -1;43617 -2;43635 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11905 B13824.150;35863 B13824.151;36094 B13824.105;36094 B13824.152;36629 B13824.106;36125 B13824.136;36637 B13824.107;36637 B13824.137;36759 B13824.108;42895 B13824.153;43018 B13824.113;43018 B13824.154;43314 B13824.114;43050 B13824.140;43322 B13824.115;43322 B13824.141;43489 B13824.116;42895 B13824.155;43018 B13824.121;43018 B13824.156;43314 B13824.122;43050 B13824.144;43322 B13824.123;43322 B13824.145;43489 B13824.124;43526 B13824.157;43571 B13824.129;43571 B13824.158;43613 B13824.130;43591 B13824.148;43617 B13824.131;43617 B13824.149;43635 B13824.132"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-152221) 8388608, degreeTerms% "11904 1;11905 -1;35863 -1;36094 -2;36629 -1;36125 -1;36637 -2;36759 -1;42895 -2;43018 -4;43314 -2;43050 -2;43322 -4;43489 -2;43526 -1;43571 -2;43613 -1;43591 -1;43617 -2;43635 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def row12 : WeightedRow := ⟨mkRat (-152221) 8388608, degreeTerms% "11904 1;11905 -1;35863 -1;36094 -2;36629 -1;36125 -1;36637 -2;36759 -1;42895 -2;43018 -4;43314 -2;43050 -2;43322 -4;43489 -2;43526 -1;43571 -2;43613 -1;43591 -1;43617 -2;43635 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11908 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-160509) 33554432, degreeTerms% "11908 1;11911 -1;21069 -1;21498 -2;21551 -1;36095 -3;36630 -6;36760 -3;43019 -3;43315 -6;43490 -3;43572 -1;43614 -2;43636 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11911 B13824.133;21069 B13824.101;21498 B13824.102;21498 B13824.103;21551 B13824.104;36095 B13824.105;36630 B13824.106;36630 B13824.107;36760 B13824.108;36095 B13824.109;36630 B13824.110;36630 B13824.111;36760 B13824.112;43019 B13824.113;43315 B13824.114;43315 B13824.115;43490 B13824.116;36095 B13824.117;36630 B13824.118;36630 B13824.119;36760 B13824.120;43019 B13824.121;43315 B13824.122;43315 B13824.123;43490 B13824.124;43019 B13824.125;43315 B13824.126;43315 B13824.127;43490 B13824.128;43572 B13824.129;43614 B13824.130;43614 B13824.131;43636 B13824.132"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11908 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-958687) 67108864, degreeTerms% "11908 1;11910 -1;21072 -1;21498 -1;21505 -1;21551 -1;36099 -3;36630 -3;36641 -3;36760 -3;43023 -3;43315 -3;43326 -3;43490 -3;43575 -1;43614 -1;43620 -1;43636 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11910 B13824.159;21072 B13824.160;21498 B13824.102;21505 B13824.135;21551 B13824.104;36099 B13824.152;36630 B13824.106;36641 B13824.137;36760 B13824.108;36099 B13824.161;36630 B13824.110;36641 B13824.139;36760 B13824.112;43023 B13824.154;43315 B13824.114;43326 B13824.141;43490 B13824.116;36099 B13824.162;36630 B13824.118;36641 B13824.143;36760 B13824.120;43023 B13824.156;43315 B13824.122;43326 B13824.145;43490 B13824.124;43023 B13824.163;43315 B13824.126;43326 B13824.147;43490 B13824.128;43575 B13824.158;43614 B13824.130;43620 B13824.149;43636 B13824.132"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-958687) 67108864, degreeTerms% "11908 1;11910 -1;21072 -1;21498 -1;21505 -1;21551 -1;36099 -3;36630 -3;36641 -3;36760 -3;43023 -3;43315 -3;43326 -3;43490 -3;43575 -1;43614 -1;43620 -1;43636 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows13888
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13904

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11908 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-572833) 67108864, degreeTerms% "11908 1;11909 -1;35864 -1;36095 -1;36099 -2;36630 -2;36641 -1;36760 -1;42896 -2;43019 -2;43023 -4;43315 -4;43326 -2;43490 -2;43527 -1;43572 -1;43575 -2;43614 -2;43620 -1;43636 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11909 B13824.150;35864 B13824.151;36095 B13824.105;36099 B13824.152;36630 B13824.106;36099 B13824.136;36630 B13824.107;36641 B13824.137;36760 B13824.108;42896 B13824.153;43019 B13824.113;43023 B13824.154;43315 B13824.114;43023 B13824.140;43315 B13824.115;43326 B13824.141;43490 B13824.116;42896 B13824.155;43019 B13824.121;43023 B13824.156;43315 B13824.122;43023 B13824.144;43315 B13824.123;43326 B13824.145;43490 B13824.124;43527 B13824.157;43572 B13824.129;43575 B13824.158;43614 B13824.130;43575 B13824.148;43614 B13824.131;43620 B13824.149;43636 B13824.132"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-572833) 67108864, degreeTerms% "11908 1;11909 -1;35864 -1;36095 -1;36099 -2;36630 -2;36641 -1;36760 -1;42896 -2;43019 -2;43023 -4;43315 -4;43326 -2;43490 -2;43527 -1;43572 -1;43575 -2;43614 -2;43620 -1;43636 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def row2 : WeightedRow := ⟨mkRat (-572833) 67108864, degreeTerms% "11908 1;11909 -1;35864 -1;36095 -1;36099 -2;36630 -2;36641 -1;36760 -1;42896 -2;43019 -2;43023 -4;43315 -4;43326 -2;43490 -2;43527 -1;43572 -1;43575 -2;43614 -2;43620 -1;43636 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11912 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-343825) 67108864, degreeTerms% "11912 1;11917 -1;21070 -1;21499 -1;21503 -1;21552 -1;36096 -1;36631 -1;36638 -1;36761 -1;36098 -2;36633 -2;36640 -2;36762 -2;43021 -2;43317 -2;43324 -2;43492 -2;43022 -1;43318 -1;43325 -1;43493 -1;43574 -1;43615 -1;43619 -1;43637 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11917 B13824.133;21070 B13824.101;21499 B13824.102;21503 B13824.103;21552 B13824.104;36096 B13824.105;36631 B13824.106;36638 B13824.107;36761 B13824.108;36098 B13824.109;36633 B13824.110;36640 B13824.111;36762 B13824.112;43021 B13824.113;43317 B13824.114;43324 B13824.115;43492 B13824.116;36098 B13824.117;36633 B13824.118;36640 B13824.119;36762 B13824.120;43021 B13824.121;43317 B13824.122;43324 B13824.123;43492 B13824.124;43022 B13824.125;43318 B13824.126;43325 B13824.127;43493 B13824.128;43574 B13824.129;43615 B13824.130;43619 B13824.131;43637 B13824.132"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11912 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-441451) 33554432, degreeTerms% "11912 1;11916 -1;21073 -1;21499 -1;21508 -1;21552 -1;36100 -1;36631 -1;36645 -1;36761 -1;36101 -2;36633 -2;36646 -2;36762 -2;43024 -2;43317 -2;43330 -2;43492 -2;43025 -1;43318 -1;43331 -1;43493 -1;43576 -1;43615 -1;43623 -1;43637 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11916 B13824.133;21073 B13824.160;21499 B13824.102;21508 B13824.135;21552 B13824.104;36100 B13824.152;36631 B13824.106;36645 B13824.137;36761 B13824.108;36101 B13824.161;36633 B13824.110;36646 B13824.139;36762 B13824.112;43024 B13824.154;43317 B13824.114;43330 B13824.141;43492 B13824.116;36101 B13824.162;36633 B13824.118;36646 B13824.143;36762 B13824.120;43024 B13824.156;43317 B13824.122;43330 B13824.145;43492 B13824.124;43025 B13824.163;43318 B13824.126;43331 B13824.147;43493 B13824.128;43576 B13824.158;43615 B13824.130;43623 B13824.149;43637 B13824.132"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11912 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1176177) 67108864, degreeTerms% "11912 1;11915 -1;21085 -1;21503 -1;21508 -1;21552 -1;36126 -1;36638 -1;36645 -1;36761 -1;36127 -2;36640 -2;36646 -2;36762 -2;43051 -2;43324 -2;43330 -2;43492 -2;43052 -1;43325 -1;43331 -1;43493 -1;43592 -1;43619 -1;43623 -1;43637 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11915 B13824.133;21085 B13824.134;21503 B13824.103;21508 B13824.135;21552 B13824.104;36126 B13824.136;36638 B13824.107;36645 B13824.137;36761 B13824.108;36127 B13824.138;36640 B13824.111;36646 B13824.139;36762 B13824.112;43051 B13824.140;43324 B13824.115;43330 B13824.141;43492 B13824.116;36127 B13824.142;36640 B13824.119;36646 B13824.143;36762 B13824.120;43051 B13824.144;43324 B13824.123;43330 B13824.145;43492 B13824.124;43052 B13824.146;43325 B13824.127;43331 B13824.147;43493 B13824.128;43592 B13824.148;43619 B13824.131;43623 B13824.149;43637 B13824.132"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11912 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-21537) 67108864, degreeTerms% "11912 1;11914 -1;35865 -1;36096 -1;36100 -1;36631 -1;36126 -1;36638 -1;36645 -1;36761 -1;42897 -2;43021 -2;43024 -2;43317 -2;43051 -2;43324 -2;43330 -2;43492 -2;43528 -1;43574 -1;43576 -1;43615 -1;43592 -1;43619 -1;43623 -1;43637 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11914 B13824.133;35865 B13824.151;36096 B13824.105;36100 B13824.152;36631 B13824.106;36126 B13824.136;36638 B13824.107;36645 B13824.137;36761 B13824.108;42897 B13824.153;43021 B13824.113;43024 B13824.154;43317 B13824.114;43051 B13824.140;43324 B13824.115;43330 B13824.141;43492 B13824.116;42897 B13824.155;43021 B13824.121;43024 B13824.156;43317 B13824.122;43051 B13824.144;43324 B13824.123;43330 B13824.145;43492 B13824.124;43528 B13824.157;43574 B13824.129;43576 B13824.158;43615 B13824.130;43592 B13824.148;43619 B13824.131;43623 B13824.149;43637 B13824.132"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11912 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-262961) 33554432, degreeTerms% "11912 1;11913 -1;35866 -1;36098 -1;36101 -1;36633 -1;36127 -1;36640 -1;36646 -1;36762 -1;42897 -1;43021 -1;43024 -1;43317 -1;43051 -1;43324 -1;43330 -1;43492 -1;42898 -1;43022 -1;43025 -1;43318 -1;43052 -1;43325 -1;43331 -1;43493 -1;43528 -1;43574 -1;43576 -1;43615 -1;43592 -1;43619 -1;43623 -1;43637 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11913 B13824.164;35866 B13824.165;36098 B13824.109;36101 B13824.161;36633 B13824.110;36127 B13824.138;36640 B13824.111;36646 B13824.139;36762 B13824.112;42897 B13824.153;43021 B13824.113;43024 B13824.154;43317 B13824.114;43051 B13824.140;43324 B13824.115;43330 B13824.141;43492 B13824.116;42898 B13824.166;43022 B13824.125;43025 B13824.163;43318 B13824.126;43052 B13824.146;43325 B13824.127;43331 B13824.147;43493 B13824.128;43528 B13824.157;43574 B13824.129;43576 B13824.158;43615 B13824.130;43592 B13824.148;43619 B13824.131;43623 B13824.149;43637 B13824.132"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-262961) 33554432, degreeTerms% "11912 1;11913 -1;35866 -1;36098 -1;36101 -1;36633 -1;36127 -1;36640 -1;36646 -1;36762 -1;42897 -1;43021 -1;43024 -1;43317 -1;43051 -1;43324 -1;43330 -1;43492 -1;42898 -1;43022 -1;43025 -1;43318 -1;43052 -1;43325 -1;43331 -1;43493 -1;43528 -1;43574 -1;43576 -1;43615 -1;43592 -1;43619 -1;43623 -1;43637 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11918 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-304169) 33554432, degreeTerms% "11918 1;11922 -1;21074 -1;21501 -1;21506 -1;21553 -1;36102 -1;36634 -1;36642 -1;36763 -1;36103 -2;36635 -2;36644 -2;36764 -2;43026 -2;43319 -2;43328 -2;43495 -2;43027 -1;43320 -1;43329 -1;43496 -1;43577 -1;43616 -1;43622 -1;43639 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11922 B13824.100;21074 B13824.101;21501 B13824.102;21506 B13824.103;21553 B13824.104;36102 B13824.105;36634 B13824.106;36642 B13824.107;36763 B13824.108;36103 B13824.109;36635 B13824.110;36644 B13824.111;36764 B13824.112;43026 B13824.113;43319 B13824.114;43328 B13824.115;43495 B13824.116;36103 B13824.117;36635 B13824.118;36644 B13824.119;36764 B13824.120;43026 B13824.121;43319 B13824.122;43328 B13824.123;43495 B13824.124;43027 B13824.125;43320 B13824.126;43329 B13824.127;43496 B13824.128;43577 B13824.129;43616 B13824.130;43622 B13824.131;43639 B13824.132"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-304169) 33554432, degreeTerms% "11918 1;11922 -1;21074 -1;21501 -1;21506 -1;21553 -1;36102 -1;36634 -1;36642 -1;36763 -1;36103 -2;36635 -2;36644 -2;36764 -2;43026 -2;43319 -2;43328 -2;43495 -2;43027 -1;43320 -1;43329 -1;43496 -1;43577 -1;43616 -1;43622 -1;43639 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11918 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-873921) 67108864, degreeTerms% "11918 1;11921 -1;21078 -1;21506 -2;21553 -1;36108 -1;36642 -2;36763 -1;36120 -2;36644 -4;36764 -2;43039 -2;43328 -4;43495 -2;43046 -1;43329 -2;43496 -1;43586 -1;43622 -2;43639 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11921 B13824.133;21078 B13824.134;21506 B13824.103;21506 B13824.135;21553 B13824.104;36108 B13824.136;36642 B13824.107;36642 B13824.137;36763 B13824.108;36120 B13824.138;36644 B13824.111;36644 B13824.139;36764 B13824.112;43039 B13824.140;43328 B13824.115;43328 B13824.141;43495 B13824.116;36120 B13824.142;36644 B13824.119;36644 B13824.143;36764 B13824.120;43039 B13824.144;43328 B13824.123;43328 B13824.145;43495 B13824.124;43046 B13824.146;43329 B13824.127;43329 B13824.147;43496 B13824.128;43586 B13824.148;43622 B13824.131;43622 B13824.149;43639 B13824.132"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11918 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-411763) 67108864, degreeTerms% "11918 1;11920 -1;35867 -1;36102 -2;36634 -1;36108 -1;36642 -2;36763 -1;42899 -2;43026 -4;43319 -2;43039 -2;43328 -4;43495 -2;43529 -1;43577 -2;43616 -1;43586 -1;43622 -2;43639 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11920 B13824.133;35867 B13824.151;36102 B13824.105;36102 B13824.152;36634 B13824.106;36108 B13824.136;36642 B13824.107;36642 B13824.137;36763 B13824.108;42899 B13824.153;43026 B13824.113;43026 B13824.154;43319 B13824.114;43039 B13824.140;43328 B13824.115;43328 B13824.141;43495 B13824.116;42899 B13824.155;43026 B13824.121;43026 B13824.156;43319 B13824.122;43039 B13824.144;43328 B13824.123;43328 B13824.145;43495 B13824.124;43529 B13824.157;43577 B13824.129;43577 B13824.158;43616 B13824.130;43586 B13824.148;43622 B13824.131;43622 B13824.149;43639 B13824.132"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11918 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1324581) 67108864, degreeTerms% "11918 1;11919 -1;35868 -1;36103 -2;36635 -1;36120 -1;36644 -2;36764 -1;42899 -1;43026 -2;43319 -1;43039 -1;43328 -2;43495 -1;42900 -1;43027 -2;43320 -1;43046 -1;43329 -2;43496 -1;43529 -1;43577 -2;43616 -1;43586 -1;43622 -2;43639 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11919 B13824.164;35868 B13824.165;36103 B13824.109;36103 B13824.161;36635 B13824.110;36120 B13824.138;36644 B13824.111;36644 B13824.139;36764 B13824.112;42899 B13824.153;43026 B13824.113;43026 B13824.154;43319 B13824.114;43039 B13824.140;43328 B13824.115;43328 B13824.141;43495 B13824.116;42900 B13824.166;43027 B13824.125;43027 B13824.163;43320 B13824.126;43046 B13824.146;43329 B13824.127;43329 B13824.147;43496 B13824.128;43529 B13824.157;43577 B13824.129;43577 B13824.158;43616 B13824.130;43586 B13824.148;43622 B13824.131;43622 B13824.149;43639 B13824.132"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1324581) 67108864, degreeTerms% "11918 1;11919 -1;35868 -1;36103 -2;36635 -1;36120 -1;36644 -2;36764 -1;42899 -1;43026 -2;43319 -1;43039 -1;43328 -2;43495 -1;42900 -1;43027 -2;43320 -1;43046 -1;43329 -2;43496 -1;43529 -1;43577 -2;43616 -1;43586 -1;43622 -2;43639 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11923 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1530961) 33554432, degreeTerms% "11923 1;11927 -1;21075 -1;21509 -2;21554 -1;36105 -1;36648 -2;36766 -1;36118 -2;36664 -4;36773 -2;43036 -2;43342 -4;43505 -2;43045 -1;43353 -2;43513 -1;43584 -1;43625 -2;43640 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11927 B13824.133;21075 B13824.101;21509 B13824.102;21509 B13824.103;21554 B13824.104;36105 B13824.105;36648 B13824.106;36648 B13824.107;36766 B13824.108;36118 B13824.109;36664 B13824.110;36664 B13824.111;36773 B13824.112;43036 B13824.113;43342 B13824.114;43342 B13824.115;43505 B13824.116;36118 B13824.117;36664 B13824.118;36664 B13824.119;36773 B13824.120;43036 B13824.121;43342 B13824.122;43342 B13824.123;43505 B13824.124;43045 B13824.125;43353 B13824.126;43353 B13824.127;43513 B13824.128;43584 B13824.129;43625 B13824.130;43625 B13824.131;43640 B13824.132"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows13904
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13920

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11923 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1969811) 67108864, degreeTerms% "11923 1;11926 -1;21086 -1;21509 -1;21520 -1;21554 -1;36129 -1;36648 -1;36672 -1;36766 -1;36134 -2;36664 -2;36675 -2;36773 -2;43054 -2;43342 -2;43358 -2;43505 -2;43062 -1;43353 -1;43363 -1;43513 -1;43594 -1;43625 -1;43631 -1;43640 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11926 B13824.159;21086 B13824.160;21509 B13824.102;21520 B13824.135;21554 B13824.104;36129 B13824.152;36648 B13824.106;36672 B13824.137;36766 B13824.108;36134 B13824.161;36664 B13824.110;36675 B13824.139;36773 B13824.112;43054 B13824.154;43342 B13824.114;43358 B13824.141;43505 B13824.116;36134 B13824.162;36664 B13824.118;36675 B13824.143;36773 B13824.120;43054 B13824.156;43342 B13824.122;43358 B13824.145;43505 B13824.124;43062 B13824.163;43353 B13824.126;43363 B13824.147;43513 B13824.128;43594 B13824.158;43625 B13824.130;43631 B13824.149;43640 B13824.132"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1969811) 67108864, degreeTerms% "11923 1;11926 -1;21086 -1;21509 -1;21520 -1;21554 -1;36129 -1;36648 -1;36672 -1;36766 -1;36134 -2;36664 -2;36675 -2;36773 -2;43054 -2;43342 -2;43358 -2;43505 -2;43062 -1;43353 -1;43363 -1;43513 -1;43594 -1;43625 -1;43631 -1;43640 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11923 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1610319) 33554432, degreeTerms% "11923 1;11925 -1;35870 -1;36105 -1;36129 -2;36648 -2;36672 -1;36766 -1;42902 -2;43036 -2;43054 -4;43342 -4;43358 -2;43505 -2;43531 -1;43584 -1;43594 -2;43625 -2;43631 -1;43640 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11925 B13824.133;35870 B13824.151;36105 B13824.105;36129 B13824.152;36648 B13824.106;36129 B13824.136;36648 B13824.107;36672 B13824.137;36766 B13824.108;42902 B13824.153;43036 B13824.113;43054 B13824.154;43342 B13824.114;43054 B13824.140;43342 B13824.115;43358 B13824.141;43505 B13824.116;42902 B13824.155;43036 B13824.121;43054 B13824.156;43342 B13824.122;43054 B13824.144;43342 B13824.123;43358 B13824.145;43505 B13824.124;43531 B13824.157;43584 B13824.129;43594 B13824.158;43625 B13824.130;43594 B13824.148;43625 B13824.131;43631 B13824.149;43640 B13824.132"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11923 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-367685) 16777216, degreeTerms% "11923 1;11924 -1;35875 -1;36118 -1;36134 -2;36664 -2;36675 -1;36773 -1;42902 -1;43036 -1;43054 -2;43342 -2;43358 -1;43505 -1;42910 -1;43045 -1;43062 -2;43353 -2;43363 -1;43513 -1;43531 -1;43584 -1;43594 -2;43625 -2;43631 -1;43640 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11924 B13824.164;35875 B13824.165;36118 B13824.109;36134 B13824.161;36664 B13824.110;36134 B13824.138;36664 B13824.111;36675 B13824.139;36773 B13824.112;42902 B13824.153;43036 B13824.113;43054 B13824.154;43342 B13824.114;43054 B13824.140;43342 B13824.115;43358 B13824.141;43505 B13824.116;42910 B13824.166;43045 B13824.125;43062 B13824.163;43353 B13824.126;43062 B13824.146;43353 B13824.127;43363 B13824.147;43513 B13824.128;43531 B13824.157;43584 B13824.129;43594 B13824.158;43625 B13824.130;43594 B13824.148;43625 B13824.131;43631 B13824.149;43640 B13824.132"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-367685) 16777216, degreeTerms% "11923 1;11924 -1;35875 -1;36118 -1;36134 -2;36664 -2;36675 -1;36773 -1;42902 -1;43036 -1;43054 -2;43342 -2;43358 -1;43505 -1;42910 -1;43045 -1;43062 -2;43353 -2;43363 -1;43513 -1;43531 -1;43584 -1;43594 -2;43625 -2;43631 -1;43640 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11928 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-210433) 8388608, degreeTerms% "11928 1;11932 -1;21076 -1;21510 -2;21555 -1;36107 -2;36650 -4;36768 -2;43037 -1;43343 -2;43506 -1;36119 -1;36665 -2;36774 -1;43038 -2;43344 -4;43507 -2;43585 -1;43626 -2;43641 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11932 B13824.133;21076 B13824.101;21510 B13824.102;21510 B13824.103;21555 B13824.104;36107 B13824.105;36650 B13824.106;36650 B13824.107;36768 B13824.108;36107 B13824.109;36650 B13824.110;36650 B13824.111;36768 B13824.112;43037 B13824.113;43343 B13824.114;43343 B13824.115;43506 B13824.116;36119 B13824.117;36665 B13824.118;36665 B13824.119;36774 B13824.120;43038 B13824.121;43344 B13824.122;43344 B13824.123;43507 B13824.124;43038 B13824.125;43344 B13824.126;43344 B13824.127;43507 B13824.128;43585 B13824.129;43626 B13824.130;43626 B13824.131;43641 B13824.132"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11928 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2163689) 67108864, degreeTerms% "11928 1;11931 -1;21087 -1;21510 -1;21521 -1;21555 -1;36130 -2;36650 -2;36673 -2;36768 -2;43055 -1;43343 -1;43359 -1;43506 -1;36135 -1;36665 -1;36676 -1;36774 -1;43056 -2;43344 -2;43360 -2;43507 -2;43595 -1;43626 -1;43632 -1;43641 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11931 B13824.159;21087 B13824.160;21510 B13824.102;21521 B13824.135;21555 B13824.104;36130 B13824.152;36650 B13824.106;36673 B13824.137;36768 B13824.108;36130 B13824.161;36650 B13824.110;36673 B13824.139;36768 B13824.112;43055 B13824.154;43343 B13824.114;43359 B13824.141;43506 B13824.116;36135 B13824.162;36665 B13824.118;36676 B13824.143;36774 B13824.120;43056 B13824.156;43344 B13824.122;43360 B13824.145;43507 B13824.124;43056 B13824.163;43344 B13824.126;43360 B13824.147;43507 B13824.128;43595 B13824.158;43626 B13824.130;43632 B13824.149;43641 B13824.132"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-2163689) 67108864, degreeTerms% "11928 1;11931 -1;21087 -1;21510 -1;21521 -1;21555 -1;36130 -2;36650 -2;36673 -2;36768 -2;43055 -1;43343 -1;43359 -1;43506 -1;36135 -1;36665 -1;36676 -1;36774 -1;43056 -2;43344 -2;43360 -2;43507 -2;43595 -1;43626 -1;43632 -1;43641 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11928 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-297117) 33554432, degreeTerms% "11928 1;11930 -1;35871 -1;36107 -1;36130 -2;36650 -2;36673 -1;36768 -1;42903 -1;43037 -1;43055 -2;43343 -2;43359 -1;43506 -1;42904 -1;43038 -1;43056 -2;43344 -2;43360 -1;43507 -1;43532 -1;43585 -1;43595 -2;43626 -2;43632 -1;43641 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11930 B13824.167;35871 B13824.151;36107 B13824.105;36130 B13824.152;36650 B13824.106;36130 B13824.136;36650 B13824.107;36673 B13824.137;36768 B13824.108;42903 B13824.153;43037 B13824.113;43055 B13824.154;43343 B13824.114;43055 B13824.140;43343 B13824.115;43359 B13824.141;43506 B13824.116;42904 B13824.155;43038 B13824.121;43056 B13824.156;43344 B13824.122;43056 B13824.144;43344 B13824.123;43360 B13824.145;43507 B13824.124;43532 B13824.157;43585 B13824.129;43595 B13824.158;43626 B13824.130;43595 B13824.148;43626 B13824.131;43632 B13824.149;43641 B13824.132"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-297117) 33554432, degreeTerms% "11928 1;11930 -1;35871 -1;36107 -1;36130 -2;36650 -2;36673 -1;36768 -1;42903 -1;43037 -1;43055 -2;43343 -2;43359 -1;43506 -1;42904 -1;43038 -1;43056 -2;43344 -2;43360 -1;43507 -1;43532 -1;43585 -1;43595 -2;43626 -2;43632 -1;43641 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11928 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3278507) 67108864, degreeTerms% "11928 1;11929 -1;35876 -1;36119 -1;36135 -2;36665 -2;36676 -1;36774 -1;42904 -2;43038 -2;43056 -4;43344 -4;43360 -2;43507 -2;43532 -1;43585 -1;43595 -2;43626 -2;43632 -1;43641 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11929 B13824.133;35876 B13824.168;36119 B13824.117;36135 B13824.162;36665 B13824.118;36135 B13824.142;36665 B13824.119;36676 B13824.143;36774 B13824.120;42904 B13824.155;43038 B13824.121;43056 B13824.156;43344 B13824.122;43056 B13824.144;43344 B13824.123;43360 B13824.145;43507 B13824.124;42904 B13824.166;43038 B13824.125;43056 B13824.163;43344 B13824.126;43056 B13824.146;43344 B13824.127;43360 B13824.147;43507 B13824.128;43532 B13824.157;43585 B13824.129;43595 B13824.158;43626 B13824.130;43595 B13824.148;43626 B13824.131;43632 B13824.149;43641 B13824.132"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11933 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (66025) 16777216, degreeTerms% "11933 1;11937 -1;21079 -1;21512 -1;21515 -1;21556 -1;36109 -1;36651 -1;36654 -1;36769 -1;36122 -2;36666 -2;36669 -2;36775 -2;43040 -2;43345 -2;43348 -2;43508 -2;43048 -1;43354 -1;43356 -1;43514 -1;43587 -1;43627 -1;43629 -1;43642 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11937 B13824.100;21079 B13824.101;21512 B13824.102;21515 B13824.103;21556 B13824.104;36109 B13824.105;36651 B13824.106;36654 B13824.107;36769 B13824.108;36122 B13824.109;36666 B13824.110;36669 B13824.111;36775 B13824.112;43040 B13824.113;43345 B13824.114;43348 B13824.115;43508 B13824.116;36122 B13824.117;36666 B13824.118;36669 B13824.119;36775 B13824.120;43040 B13824.121;43345 B13824.122;43348 B13824.123;43508 B13824.124;43048 B13824.125;43354 B13824.126;43356 B13824.127;43514 B13824.128;43587 B13824.129;43627 B13824.130;43629 B13824.131;43642 B13824.132"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (66025) 16777216, degreeTerms% "11933 1;11937 -1;21079 -1;21512 -1;21515 -1;21556 -1;36109 -1;36651 -1;36654 -1;36769 -1;36122 -2;36666 -2;36669 -2;36775 -2;43040 -2;43345 -2;43348 -2;43508 -2;43048 -1;43354 -1;43356 -1;43514 -1;43587 -1;43627 -1;43629 -1;43642 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11933 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-458359) 16777216, degreeTerms% "11933 1;11936 -1;21088 -1;21515 -2;21556 -1;36131 -1;36654 -2;36769 -1;36136 -2;36669 -4;36775 -2;43057 -2;43348 -4;43508 -2;43063 -1;43356 -2;43514 -1;43596 -1;43629 -2;43642 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11936 B13824.133;21088 B13824.134;21515 B13824.103;21515 B13824.135;21556 B13824.104;36131 B13824.136;36654 B13824.107;36654 B13824.137;36769 B13824.108;36136 B13824.138;36669 B13824.111;36669 B13824.139;36775 B13824.112;43057 B13824.140;43348 B13824.115;43348 B13824.141;43508 B13824.116;36136 B13824.142;36669 B13824.119;36669 B13824.143;36775 B13824.120;43057 B13824.144;43348 B13824.123;43348 B13824.145;43508 B13824.124;43063 B13824.146;43356 B13824.127;43356 B13824.147;43514 B13824.128;43596 B13824.148;43629 B13824.131;43629 B13824.149;43642 B13824.132"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11933 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (3097) 16777216, degreeTerms% "11933 1;11935 -1;35872 -1;36109 -2;36651 -1;36131 -1;36654 -2;36769 -1;42905 -2;43040 -4;43345 -2;43057 -2;43348 -4;43508 -2;43533 -1;43587 -2;43627 -1;43596 -1;43629 -2;43642 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11935 B13824.133;35872 B13824.151;36109 B13824.105;36109 B13824.152;36651 B13824.106;36131 B13824.136;36654 B13824.107;36654 B13824.137;36769 B13824.108;42905 B13824.153;43040 B13824.113;43040 B13824.154;43345 B13824.114;43057 B13824.140;43348 B13824.115;43348 B13824.141;43508 B13824.116;42905 B13824.155;43040 B13824.121;43040 B13824.156;43345 B13824.122;43057 B13824.144;43348 B13824.123;43348 B13824.145;43508 B13824.124;43533 B13824.157;43587 B13824.129;43587 B13824.158;43627 B13824.130;43596 B13824.148;43629 B13824.131;43629 B13824.149;43642 B13824.132"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11933 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (227383) 67108864, degreeTerms% "11933 1;11934 -1;35877 -1;36122 -2;36666 -1;36136 -1;36669 -2;36775 -1;42905 -1;43040 -2;43345 -1;43057 -1;43348 -2;43508 -1;42911 -1;43048 -2;43354 -1;43063 -1;43356 -2;43514 -1;43533 -1;43587 -2;43627 -1;43596 -1;43629 -2;43642 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11934 B13824.164;35877 B13824.165;36122 B13824.109;36122 B13824.161;36666 B13824.110;36136 B13824.138;36669 B13824.111;36669 B13824.139;36775 B13824.112;42905 B13824.153;43040 B13824.113;43040 B13824.154;43345 B13824.114;43057 B13824.140;43348 B13824.115;43348 B13824.141;43508 B13824.116;42911 B13824.166;43048 B13824.125;43048 B13824.163;43354 B13824.126;43063 B13824.146;43356 B13824.127;43356 B13824.147;43514 B13824.128;43533 B13824.157;43587 B13824.129;43587 B13824.158;43627 B13824.130;43596 B13824.148;43629 B13824.131;43629 B13824.149;43642 B13824.132"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows13920
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13936

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11933 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (227383) 67108864, degreeTerms% "11933 1;11934 -1;35877 -1;36122 -2;36666 -1;36136 -1;36669 -2;36775 -1;42905 -1;43040 -2;43345 -1;43057 -1;43348 -2;43508 -1;42911 -1;43048 -2;43354 -1;43063 -1;43356 -2;43514 -1;43533 -1;43587 -2;43627 -1;43596 -1;43629 -2;43642 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11934 B13824.164;35877 B13824.165;36122 B13824.109;36122 B13824.161;36666 B13824.110;36136 B13824.138;36669 B13824.111;36669 B13824.139;36775 B13824.112;42905 B13824.153;43040 B13824.113;43040 B13824.154;43345 B13824.114;43057 B13824.140;43348 B13824.115;43348 B13824.141;43508 B13824.116;42911 B13824.166;43048 B13824.125;43048 B13824.163;43354 B13824.126;43063 B13824.146;43356 B13824.127;43356 B13824.147;43514 B13824.128;43533 B13824.157;43587 B13824.129;43587 B13824.158;43627 B13824.130;43596 B13824.148;43629 B13824.131;43629 B13824.149;43642 B13824.132"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11938 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-516249) 33554432, degreeTerms% "11938 1;11942 -1;21080 -1;21513 -1;21516 -1;21557 -1;36110 -1;36653 -2;36655 -1;36771 -2;36121 -1;36668 -1;43041 -1;43346 -1;43349 -1;43509 -1;36123 -1;36667 -1;36670 -1;36776 -1;43042 -1;43347 -2;43350 -1;43510 -2;43047 -1;43355 -1;43588 -1;43628 -1;43630 -1;43643 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11942 B13824.169;21080 B13824.101;21513 B13824.102;21516 B13824.103;21557 B13824.104;36110 B13824.105;36653 B13824.106;36655 B13824.107;36771 B13824.108;36121 B13824.109;36653 B13824.170;36668 B13824.111;36771 B13824.171;43041 B13824.113;43346 B13824.114;43349 B13824.115;43509 B13824.116;36123 B13824.117;36667 B13824.118;36670 B13824.119;36776 B13824.120;43042 B13824.121;43347 B13824.122;43350 B13824.123;43510 B13824.124;43047 B13824.125;43347 B13824.172;43355 B13824.127;43510 B13824.173;43588 B13824.129;43628 B13824.130;43630 B13824.131;43643 B13824.132"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11938 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-516249) 33554432, degreeTerms% "11938 1;11942 -1;21080 -1;21513 -1;21516 -1;21557 -1;36121 -1;36653 -2;36668 -1;36771 -2;36110 -1;36655 -1;43041 -1;43346 -1;43349 -1;43509 -1;36123 -1;36667 -1;36670 -1;36776 -1;43047 -1;43347 -2;43355 -1;43510 -2;43042 -1;43350 -1;43588 -1;43628 -1;43630 -1;43643 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11942 B13824.169;21080 B13824.101;21513 B13824.102;21516 B13824.103;21557 B13824.104;36110 B13824.105;36653 B13824.106;36655 B13824.107;36771 B13824.108;36121 B13824.109;36653 B13824.170;36668 B13824.111;36771 B13824.171;43041 B13824.113;43346 B13824.114;43349 B13824.115;43509 B13824.116;36123 B13824.117;36667 B13824.118;36670 B13824.119;36776 B13824.120;43042 B13824.121;43347 B13824.122;43350 B13824.123;43510 B13824.124;43047 B13824.125;43347 B13824.172;43355 B13824.127;43510 B13824.173;43588 B13824.129;43628 B13824.130;43630 B13824.131;43643 B13824.132"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11938 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-968553) 67108864, degreeTerms% "11938 1;11941 -1;21089 -1;21516 -2;21557 -1;36132 -2;36655 -2;36668 -2;36771 -2;43058 -1;43349 -2;43509 -1;36137 -1;36670 -2;36776 -1;43059 -2;43350 -2;43355 -2;43510 -2;43597 -1;43630 -2;43643 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11941 B13824.133;21089 B13824.134;21516 B13824.103;21516 B13824.174;21557 B13824.104;36132 B13824.136;36655 B13824.107;36668 B13824.137;36771 B13824.108;36132 B13824.175;36668 B13824.111;36655 B13824.139;36771 B13824.171;43058 B13824.140;43349 B13824.115;43349 B13824.176;43509 B13824.116;36137 B13824.142;36670 B13824.119;36670 B13824.177;36776 B13824.120;43059 B13824.144;43350 B13824.123;43355 B13824.145;43510 B13824.124;43059 B13824.178;43355 B13824.127;43350 B13824.147;43510 B13824.173;43597 B13824.148;43630 B13824.131;43630 B13824.179;43643 B13824.132"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11938 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1272187) 67108864, degreeTerms% "11938 1;11940 -1;35873 -1;36110 -1;36121 -1;36653 -1;36132 -1;36655 -1;36668 -1;36771 -1;42906 -1;43041 -2;43346 -1;43058 -1;43349 -2;43509 -1;42907 -1;43042 -1;43047 -1;43347 -1;43059 -1;43350 -1;43355 -1;43510 -1;43534 -1;43588 -2;43628 -1;43597 -1;43630 -2;43643 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11940 B13824.169;35873 B13824.151;36110 B13824.105;36121 B13824.152;36653 B13824.106;36132 B13824.136;36655 B13824.107;36668 B13824.137;36771 B13824.108;42906 B13824.153;43041 B13824.113;43041 B13824.180;43346 B13824.114;43058 B13824.140;43349 B13824.115;43349 B13824.176;43509 B13824.116;42907 B13824.155;43042 B13824.121;43047 B13824.156;43347 B13824.122;43059 B13824.144;43350 B13824.123;43355 B13824.145;43510 B13824.124;43534 B13824.157;43588 B13824.129;43588 B13824.181;43628 B13824.130;43597 B13824.148;43630 B13824.131;43630 B13824.179;43643 B13824.132"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11938 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1272187) 67108864, degreeTerms% "11938 1;11940 -1;35873 -1;36121 -1;36110 -1;36653 -1;36132 -1;36668 -1;36655 -1;36771 -1;42906 -1;43041 -2;43346 -1;43058 -1;43349 -2;43509 -1;42907 -1;43047 -1;43042 -1;43347 -1;43059 -1;43355 -1;43350 -1;43510 -1;43534 -1;43588 -2;43628 -1;43597 -1;43630 -2;43643 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11940 B13824.169;35873 B13824.151;36110 B13824.105;36121 B13824.152;36653 B13824.106;36132 B13824.136;36655 B13824.107;36668 B13824.137;36771 B13824.108;42906 B13824.153;43041 B13824.113;43041 B13824.180;43346 B13824.114;43058 B13824.140;43349 B13824.115;43349 B13824.176;43509 B13824.116;42907 B13824.155;43042 B13824.121;43047 B13824.156;43347 B13824.122;43059 B13824.144;43350 B13824.123;43355 B13824.145;43510 B13824.124;43534 B13824.157;43588 B13824.129;43588 B13824.181;43628 B13824.130;43597 B13824.148;43630 B13824.131;43630 B13824.179;43643 B13824.132"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨4095, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11938 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-555755) 33554432, degreeTerms% "11938 1;11939 -1;35878 -1;36123 -2;36667 -1;36137 -1;36670 -2;36776 -1;42907 -2;43042 -2;43047 -2;43347 -2;43059 -2;43350 -2;43355 -2;43510 -2;43534 -1;43588 -2;43628 -1;43597 -1;43630 -2;43643 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11939 B13824.133;35878 B13824.168;36123 B13824.117;36123 B13824.182;36667 B13824.118;36137 B13824.142;36670 B13824.119;36670 B13824.177;36776 B13824.120;42907 B13824.155;43042 B13824.121;43047 B13824.156;43347 B13824.122;43059 B13824.144;43350 B13824.123;43355 B13824.145;43510 B13824.124;42907 B13824.183;43047 B13824.125;43042 B13824.163;43347 B13824.172;43059 B13824.178;43355 B13824.127;43350 B13824.147;43510 B13824.173;43534 B13824.157;43588 B13824.129;43588 B13824.181;43628 B13824.130;43597 B13824.148;43630 B13824.131;43630 B13824.179;43643 B13824.132"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask04095.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02362 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3238773) 67108864, degreeTerms% "02362 1;02363 -1;11947 -1;12448 -1;13106 -3;13289 -3;13934 -3;14210 -3;14375 -1;14467 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02363 B13824.184;11947 B13824.185;12448 B13824.186;13106 B13824.187;13289 B13824.188;13106 B13824.189;13289 B13824.190;13934 B13824.191;14210 B13824.192;13106 B13824.193;13289 B13824.194;13934 B13824.195;14210 B13824.196;13934 B13824.197;14210 B13824.198;14375 B13824.199;14467 B13824.200"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02362 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (37523) 67108864, degreeTerms% "02362 1;02369 -1;04671 -1;12448 -1;06942 -3;13289 -3;09440 -3;14210 -3;12263 -1;14467 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02369 B13824.184;04671 B13824.201;06942 B13824.202;06942 B13824.203;09440 B13824.204;06942 B13824.205;09440 B13824.206;09440 B13824.207;12263 B13824.208;12448 B13824.186;13289 B13824.188;13289 B13824.190;14210 B13824.192;13289 B13824.194;14210 B13824.196;14210 B13824.198;14467 B13824.200"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02362 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-405971) 33554432, degreeTerms% "02362 1;02365 -1;05949 -1;13106 -1;06942 -1;13289 -1;09003 -2;13934 -2;09440 -2;14210 -2;12182 -1;14375 -1;12263 -1;14467 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02365 B13824.209;05949 B13824.210;06942 B13824.202;09003 B13824.211;09440 B13824.204;09003 B13824.212;09440 B13824.206;12182 B13824.213;12263 B13824.208;13106 B13824.187;13289 B13824.188;13934 B13824.191;14210 B13824.192;13934 B13824.195;14210 B13824.196;14375 B13824.199;14467 B13824.200"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-405971) 33554432, degreeTerms% "02362 1;02365 -1;05949 -1;13106 -1;06942 -1;13289 -1;09003 -2;13934 -2;09440 -2;14210 -2;12182 -1;14375 -1;12263 -1;14467 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def row11 : WeightedRow := ⟨mkRat (-405971) 33554432, degreeTerms% "02362 1;02365 -1;05949 -1;13106 -1;06942 -1;13289 -1;09003 -2;13934 -2;09440 -2;14210 -2;12182 -1;14375 -1;12263 -1;14467 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11943 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3449813) 67108864, degreeTerms% "11943 1;11947 -1;21558 -1;23217 -1;23241 -3;30891 -3;30975 -3;37873 -3;38010 -1;43658 -1;43736 -1;43818 -1;43840 -3;43897 -3;43948 -3;44009 -3;44071 -1;44135 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11947 B13824.214;21558 B13824.215;23217 B13824.216;23241 B13824.217;30891 B13824.218;23241 B13824.219;30891 B13824.220;30975 B13824.221;37873 B13824.222;23241 B13824.223;30891 B13824.224;30975 B13824.225;37873 B13824.226;30975 B13824.227;37873 B13824.228;38010 B13824.229;43658 B13824.230;43736 B13824.231;43818 B13824.232;43840 B13824.233;43897 B13824.234;43840 B13824.235;43897 B13824.236;43948 B13824.237;44009 B13824.238;43840 B13824.239;43897 B13824.240;43948 B13824.241;44009 B13824.242;43948 B13824.243;44009 B13824.244;44071 B13824.245;44135 B13824.246"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11943 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-19185) 33554432, degreeTerms% "11943 1;11946 -1;21667 -1;23217 -1;25094 -3;30891 -3;34758 -3;37873 -3;43644 -1;43658 -1;23580 -1;43818 -1;32444 -3;43897 -3;38637 -3;44009 -3;44098 -1;44135 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11946 B13824.214;21667 B13824.247;23217 B13824.216;25094 B13824.248;30891 B13824.218;25094 B13824.249;30891 B13824.220;34758 B13824.250;37873 B13824.222;25094 B13824.251;30891 B13824.224;34758 B13824.252;37873 B13824.226;34758 B13824.253;37873 B13824.228;43644 B13824.254;43658 B13824.230;23580 B13824.255;43818 B13824.232;32444 B13824.256;43897 B13824.234;32444 B13824.257;43897 B13824.236;38637 B13824.258;44009 B13824.238;32444 B13824.259;43897 B13824.240;38637 B13824.260;44009 B13824.242;38637 B13824.261;44009 B13824.244;44098 B13824.262;44135 B13824.246"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11943 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-70831) 67108864, degreeTerms% "11943 1;11945 -1;21978 -1;23241 -1;25094 -1;30891 -1;28129 -2;30975 -2;34758 -2;37873 -2;37852 -1;38010 -1;43644 -1;43658 -1;31646 -1;43840 -1;32444 -1;43897 -1;38371 -2;43948 -2;38637 -2;44009 -2;44042 -1;44071 -1;44098 -1;44135 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11945 B13824.263;21978 B13824.264;23241 B13824.217;25094 B13824.248;30891 B13824.218;28129 B13824.265;30975 B13824.221;34758 B13824.250;37873 B13824.222;28129 B13824.266;30975 B13824.225;34758 B13824.252;37873 B13824.226;37852 B13824.267;38010 B13824.229;43644 B13824.254;43658 B13824.230;31646 B13824.268;43840 B13824.233;32444 B13824.256;43897 B13824.234;38371 B13824.269;43948 B13824.237;38637 B13824.258;44009 B13824.238;38371 B13824.270;43948 B13824.241;38637 B13824.260;44009 B13824.242;44042 B13824.271;44071 B13824.245;44098 B13824.262;44135 B13824.246"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-70831) 67108864, degreeTerms% "11943 1;11945 -1;21978 -1;23241 -1;25094 -1;30891 -1;28129 -2;30975 -2;34758 -2;37873 -2;37852 -1;38010 -1;43644 -1;43658 -1;31646 -1;43840 -1;32444 -1;43897 -1;38371 -2;43948 -2;38637 -2;44009 -2;44042 -1;44071 -1;44098 -1;44135 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows13936
end
end

/- ENReplay.Batches.Degree.B0218 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows13952

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11943 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-70831) 67108864, degreeTerms% "11943 1;11945 -1;21978 -1;23241 -1;25094 -1;30891 -1;28129 -2;30975 -2;34758 -2;37873 -2;37852 -1;38010 -1;43644 -1;43658 -1;31646 -1;43840 -1;32444 -1;43897 -1;38371 -2;43948 -2;38637 -2;44009 -2;44042 -1;44071 -1;44098 -1;44135 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11945 B13824.263;21978 B13824.264;23241 B13824.217;25094 B13824.248;30891 B13824.218;28129 B13824.265;30975 B13824.221;34758 B13824.250;37873 B13824.222;28129 B13824.266;30975 B13824.225;34758 B13824.252;37873 B13824.226;37852 B13824.267;38010 B13824.229;43644 B13824.254;43658 B13824.230;31646 B13824.268;43840 B13824.233;32444 B13824.256;43897 B13824.234;38371 B13824.269;43948 B13824.237;38637 B13824.258;44009 B13824.238;38371 B13824.270;43948 B13824.241;38637 B13824.260;44009 B13824.242;44042 B13824.271;44071 B13824.245;44098 B13824.262;44135 B13824.246"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11943 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (556455) 33554432, degreeTerms% "11943 1;11944 -1;23213 -1;43736 -1;23580 -1;43818 -1;31646 -3;43840 -3;32444 -3;43897 -3;38371 -3;43948 -3;38637 -3;44009 -3;44042 -1;44071 -1;44098 -1;44135 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11944 B13824.214;23213 B13824.272;43736 B13824.231;23580 B13824.255;43818 B13824.232;31646 B13824.268;43840 B13824.233;32444 B13824.256;43897 B13824.234;31646 B13824.273;43840 B13824.235;32444 B13824.257;43897 B13824.236;38371 B13824.269;43948 B13824.237;38637 B13824.258;44009 B13824.238;31646 B13824.274;43840 B13824.239;32444 B13824.259;43897 B13824.240;38371 B13824.270;43948 B13824.241;38637 B13824.260;44009 B13824.242;38371 B13824.275;43948 B13824.243;38637 B13824.261;44009 B13824.244;44042 B13824.271;44071 B13824.245;44098 B13824.262;44135 B13824.246"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11948 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (778665) 67108864, degreeTerms% "11948 1;11952 -1;21559 -1;23219 -1;23243 -3;30893 -3;30977 -3;37875 -3;38012 -1;43660 -1;43731 -1;43819 -1;43841 -3;43898 -3;43949 -3;44010 -3;44072 -1;44136 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11952 B13824.214;21559 B13824.215;23219 B13824.216;23243 B13824.217;30893 B13824.218;23243 B13824.219;30893 B13824.220;30977 B13824.221;37875 B13824.222;23243 B13824.223;30893 B13824.224;30977 B13824.225;37875 B13824.226;30977 B13824.227;37875 B13824.228;38012 B13824.229;43660 B13824.230;43731 B13824.231;43819 B13824.232;43841 B13824.233;43898 B13824.234;43841 B13824.235;43898 B13824.236;43949 B13824.237;44010 B13824.238;43841 B13824.239;43898 B13824.240;43949 B13824.241;44010 B13824.242;43949 B13824.243;44010 B13824.244;44072 B13824.245;44136 B13824.246"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11948 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-584533) 33554432, degreeTerms% "11948 1;11951 -1;21670 -1;23219 -1;25099 -3;30893 -3;34762 -3;37875 -3;43645 -1;43660 -1;23582 -1;43819 -1;32446 -3;43898 -3;38639 -3;44010 -3;44100 -1;44136 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11951 B13824.214;21670 B13824.247;23219 B13824.216;25099 B13824.248;30893 B13824.218;25099 B13824.249;30893 B13824.220;34762 B13824.250;37875 B13824.222;25099 B13824.251;30893 B13824.224;34762 B13824.252;37875 B13824.226;34762 B13824.253;37875 B13824.228;43645 B13824.254;43660 B13824.230;23582 B13824.255;43819 B13824.232;32446 B13824.256;43898 B13824.234;32446 B13824.257;43898 B13824.236;38639 B13824.258;44010 B13824.238;32446 B13824.259;43898 B13824.240;38639 B13824.260;44010 B13824.242;38639 B13824.261;44010 B13824.244;44100 B13824.262;44136 B13824.246"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11948 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (99991) 33554432, degreeTerms% "11948 1;11950 -1;21979 -1;23243 -1;25099 -1;30893 -1;28130 -2;30977 -2;34762 -2;37875 -2;37853 -1;38012 -1;43645 -1;43660 -1;31633 -1;43841 -1;32446 -1;43898 -1;38373 -2;43949 -2;38639 -2;44010 -2;44044 -1;44072 -1;44100 -1;44136 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11950 B13824.263;21979 B13824.264;23243 B13824.217;25099 B13824.248;30893 B13824.218;28130 B13824.265;30977 B13824.221;34762 B13824.250;37875 B13824.222;28130 B13824.266;30977 B13824.225;34762 B13824.252;37875 B13824.226;37853 B13824.267;38012 B13824.229;43645 B13824.254;43660 B13824.230;31633 B13824.276;43841 B13824.233;32446 B13824.256;43898 B13824.234;38373 B13824.269;43949 B13824.237;38639 B13824.258;44010 B13824.238;38373 B13824.270;43949 B13824.241;38639 B13824.260;44010 B13824.242;44044 B13824.271;44072 B13824.245;44100 B13824.262;44136 B13824.246"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (99991) 33554432, degreeTerms% "11948 1;11950 -1;21979 -1;23243 -1;25099 -1;30893 -1;28130 -2;30977 -2;34762 -2;37875 -2;37853 -1;38012 -1;43645 -1;43660 -1;31633 -1;43841 -1;32446 -1;43898 -1;38373 -2;43949 -2;38639 -2;44010 -2;44044 -1;44072 -1;44100 -1;44136 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def row6 : WeightedRow := ⟨mkRat (99991) 33554432, degreeTerms% "11948 1;11950 -1;21979 -1;23243 -1;25099 -1;30893 -1;28130 -2;30977 -2;34762 -2;37875 -2;37853 -1;38012 -1;43645 -1;43660 -1;31633 -1;43841 -1;32446 -1;43898 -1;38373 -2;43949 -2;38639 -2;44010 -2;44044 -1;44072 -1;44100 -1;44136 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11948 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (290607) 8388608, degreeTerms% "11948 1;11949 -1;23202 -1;43731 -1;23582 -1;43819 -1;31633 -3;43841 -3;32446 -3;43898 -3;38373 -3;43949 -3;38639 -3;44010 -3;44044 -1;44072 -1;44100 -1;44136 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11949 B13824.214;23202 B13824.272;43731 B13824.231;23582 B13824.255;43819 B13824.232;31633 B13824.276;43841 B13824.233;32446 B13824.256;43898 B13824.234;31633 B13824.277;43841 B13824.235;32446 B13824.257;43898 B13824.236;38373 B13824.269;43949 B13824.237;38639 B13824.258;44010 B13824.238;31633 B13824.278;43841 B13824.239;32446 B13824.259;43898 B13824.240;38373 B13824.270;43949 B13824.241;38639 B13824.260;44010 B13824.242;38373 B13824.275;43949 B13824.243;38639 B13824.261;44010 B13824.244;44044 B13824.271;44072 B13824.245;44100 B13824.262;44136 B13824.246"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02309 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-286881) 16777216, degreeTerms% "02309 1;02310 -1;11958 -1;12454 -1;13042 -1;13203 -1;13069 -2;13247 -2;13847 -2;14123 -2;13902 -1;14178 -1;14340 -1;14432 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02310 B13824.184;11958 B13824.185;12454 B13824.186;13042 B13824.187;13203 B13824.188;13069 B13824.189;13247 B13824.190;13847 B13824.191;14123 B13824.192;13069 B13824.193;13247 B13824.194;13847 B13824.195;14123 B13824.196;13902 B13824.197;14178 B13824.198;14340 B13824.199;14432 B13824.200"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02309 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-352637) 67108864, degreeTerms% "02309 1;02320 -1;04654 -1;12454 -1;06831 -1;13203 -1;06876 -2;13247 -2;09377 -2;14123 -2;09414 -1;14178 -1;12246 -1;14432 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02320 B13824.184;04654 B13824.201;06831 B13824.202;06876 B13824.203;09377 B13824.204;06876 B13824.205;09377 B13824.206;09414 B13824.207;12246 B13824.208;12454 B13824.186;13203 B13824.188;13247 B13824.190;14123 B13824.192;13247 B13824.194;14123 B13824.196;14178 B13824.198;14432 B13824.200"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02309 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-570045) 33554432, degreeTerms% "02309 1;02316 -1;05896 -1;13042 -1;06831 -1;13203 -1;08929 -2;13847 -2;09377 -2;14123 -2;12150 -1;14340 -1;12246 -1;14432 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02316 B13824.184;05896 B13824.210;06831 B13824.202;08929 B13824.211;09377 B13824.204;08929 B13824.212;09377 B13824.206;12150 B13824.213;12246 B13824.208;13042 B13824.187;13203 B13824.188;13847 B13824.191;14123 B13824.192;13847 B13824.195;14123 B13824.196;14340 B13824.199;14432 B13824.200"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02309 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-921197) 67108864, degreeTerms% "02309 1;02312 -1;05919 -1;13069 -1;06876 -1;13247 -1;08929 -1;13847 -1;09377 -1;14123 -1;08977 -1;13902 -1;09414 -1;14178 -1;12150 -1;14340 -1;12246 -1;14432 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02312 B13824.279;05919 B13824.280;06876 B13824.203;08929 B13824.211;09377 B13824.204;08977 B13824.281;09414 B13824.207;12150 B13824.213;12246 B13824.208;13069 B13824.189;13247 B13824.190;13847 B13824.191;14123 B13824.192;13902 B13824.197;14178 B13824.198;14340 B13824.199;14432 B13824.200"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-921197) 67108864, degreeTerms% "02309 1;02312 -1;05919 -1;13069 -1;06876 -1;13247 -1;08929 -1;13847 -1;09377 -1;14123 -1;08977 -1;13902 -1;09414 -1;14178 -1;12150 -1;14340 -1;12246 -1;14432 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11953 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (419369) 16777216, degreeTerms% "11953 1;11958 -1;21560 -1;23220 -1;23244 -1;30894 -1;23247 -2;30895 -2;30979 -2;37876 -2;30982 -1;37878 -1;38014 -1;43662 -1;43738 -1;43822 -1;43844 -1;43899 -1;43846 -2;43900 -2;43950 -2;44011 -2;43951 -1;44012 -1;44073 -1;44137 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11958 B13824.214;21560 B13824.215;23220 B13824.216;23244 B13824.217;30894 B13824.218;23247 B13824.219;30895 B13824.220;30979 B13824.221;37876 B13824.222;23247 B13824.223;30895 B13824.224;30979 B13824.225;37876 B13824.226;30982 B13824.227;37878 B13824.228;38014 B13824.229;43662 B13824.230;43738 B13824.231;43822 B13824.232;43844 B13824.233;43899 B13824.234;43846 B13824.235;43900 B13824.236;43950 B13824.237;44011 B13824.238;43846 B13824.239;43900 B13824.240;43950 B13824.241;44011 B13824.242;43951 B13824.243;44012 B13824.244;44073 B13824.245;44137 B13824.246"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11953 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-938313) 33554432, degreeTerms% "11953 1;11957 -1;21668 -1;23220 -1;25087 -1;30894 -1;25095 -2;30895 -2;34752 -2;37876 -2;34759 -1;37878 -1;43646 -1;43662 -1;23576 -1;43822 -1;32421 -1;43899 -1;32430 -2;43900 -2;38614 -2;44011 -2;38631 -1;44012 -1;44091 -1;44137 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11957 B13824.214;21668 B13824.247;23220 B13824.216;25087 B13824.248;30894 B13824.218;25095 B13824.249;30895 B13824.220;34752 B13824.250;37876 B13824.222;25095 B13824.251;30895 B13824.224;34752 B13824.252;37876 B13824.226;34759 B13824.253;37878 B13824.228;43646 B13824.254;43662 B13824.230;23576 B13824.255;43822 B13824.232;32421 B13824.256;43899 B13824.234;32430 B13824.257;43900 B13824.236;38614 B13824.258;44011 B13824.238;32430 B13824.259;43900 B13824.240;38614 B13824.260;44011 B13824.242;38631 B13824.261;44012 B13824.244;44091 B13824.262;44137 B13824.246"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11953 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-218917) 67108864, degreeTerms% "11953 1;11956 -1;21961 -1;23244 -1;25087 -1;30894 -1;28114 -2;30979 -2;34752 -2;37876 -2;37855 -1;38014 -1;43646 -1;43662 -1;31637 -1;43844 -1;32421 -1;43899 -1;38356 -2;43950 -2;38614 -2;44011 -2;44035 -1;44073 -1;44091 -1;44137 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11956 B13824.214;21961 B13824.264;23244 B13824.217;25087 B13824.248;30894 B13824.218;28114 B13824.265;30979 B13824.221;34752 B13824.250;37876 B13824.222;28114 B13824.266;30979 B13824.225;34752 B13824.252;37876 B13824.226;37855 B13824.267;38014 B13824.229;43646 B13824.254;43662 B13824.230;31637 B13824.268;43844 B13824.233;32421 B13824.256;43899 B13824.234;38356 B13824.269;43950 B13824.237;38614 B13824.258;44011 B13824.238;38356 B13824.270;43950 B13824.241;38614 B13824.260;44011 B13824.242;44035 B13824.271;44073 B13824.245;44091 B13824.262;44137 B13824.246"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows13952
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13968

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11953 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (82943) 8388608, degreeTerms% "11953 1;11955 -1;21980 -1;23247 -1;25095 -1;30895 -1;28114 -1;30979 -1;34752 -1;37876 -1;28131 -1;30982 -1;34759 -1;37878 -1;37855 -1;38014 -1;43646 -1;43662 -1;31641 -1;43846 -1;32430 -1;43900 -1;38356 -1;43950 -1;38614 -1;44011 -1;38365 -1;43951 -1;38631 -1;44012 -1;44035 -1;44073 -1;44091 -1;44137 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11955 B13824.282;21980 B13824.283;23247 B13824.219;25095 B13824.249;30895 B13824.220;28114 B13824.265;30979 B13824.221;34752 B13824.250;37876 B13824.222;28131 B13824.284;30982 B13824.227;34759 B13824.253;37878 B13824.228;37855 B13824.267;38014 B13824.229;43646 B13824.254;43662 B13824.230;31641 B13824.273;43846 B13824.235;32430 B13824.257;43900 B13824.236;38356 B13824.269;43950 B13824.237;38614 B13824.258;44011 B13824.238;38365 B13824.275;43951 B13824.243;38631 B13824.261;44012 B13824.244;44035 B13824.271;44073 B13824.245;44091 B13824.262;44137 B13824.246"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (82943) 8388608, degreeTerms% "11953 1;11955 -1;21980 -1;23247 -1;25095 -1;30895 -1;28114 -1;30979 -1;34752 -1;37876 -1;28131 -1;30982 -1;34759 -1;37878 -1;37855 -1;38014 -1;43646 -1;43662 -1;31641 -1;43846 -1;32430 -1;43900 -1;38356 -1;43950 -1;38614 -1;44011 -1;38365 -1;43951 -1;38631 -1;44012 -1;44035 -1;44073 -1;44091 -1;44137 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11953 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-4007027) 67108864, degreeTerms% "11953 1;11954 -1;23210 -1;43738 -1;23576 -1;43822 -1;31637 -1;43844 -1;32421 -1;43899 -1;31641 -2;43846 -2;32430 -2;43900 -2;38356 -2;43950 -2;38614 -2;44011 -2;38365 -1;43951 -1;38631 -1;44012 -1;44035 -1;44073 -1;44091 -1;44137 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11954 B13824.214;23210 B13824.272;43738 B13824.231;23576 B13824.255;43822 B13824.232;31637 B13824.268;43844 B13824.233;32421 B13824.256;43899 B13824.234;31641 B13824.273;43846 B13824.235;32430 B13824.257;43900 B13824.236;38356 B13824.269;43950 B13824.237;38614 B13824.258;44011 B13824.238;31641 B13824.274;43846 B13824.239;32430 B13824.259;43900 B13824.240;38356 B13824.270;43950 B13824.241;38614 B13824.260;44011 B13824.242;38365 B13824.275;43951 B13824.243;38631 B13824.261;44012 B13824.244;44035 B13824.271;44073 B13824.245;44091 B13824.262;44137 B13824.246"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02373 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1787959) 33554432, degreeTerms% "02373 1;02374 -1;11964 -1;12469 -1;13080 -2;13307 -2;13953 -1;14229 -1;13122 -1;13314 -1;13959 -2;14235 -2;14384 -1;14476 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02374 B13824.184;11964 B13824.185;12469 B13824.186;13080 B13824.285;13307 B13824.188;13080 B13824.286;13307 B13824.190;13953 B13824.191;14229 B13824.192;13122 B13824.193;13314 B13824.194;13959 B13824.195;14235 B13824.196;13959 B13824.197;14235 B13824.198;14384 B13824.199;14476 B13824.200"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02373 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1366395) 67108864, degreeTerms% "02373 1;02384 -1;04680 -1;12469 -1;06948 -2;13307 -2;09445 -1;14229 -1;06961 -1;13314 -1;09450 -2;14235 -2;12267 -1;14476 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02384 B13824.184;04680 B13824.201;06948 B13824.202;06948 B13824.203;09445 B13824.204;06961 B13824.205;09450 B13824.206;09450 B13824.207;12267 B13824.208;12469 B13824.186;13307 B13824.188;13307 B13824.190;14229 B13824.192;13314 B13824.194;14235 B13824.196;14235 B13824.198;14476 B13824.200"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02373 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-28855) 8388608, degreeTerms% "02373 1;02379 -1;05936 -1;13080 -1;06948 -1;13307 -1;09009 -1;13953 -1;09445 -1;14229 -1;09015 -1;13959 -1;09450 -1;14235 -1;12187 -1;14384 -1;12267 -1;14476 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02379 B13824.287;05936 B13824.288;06948 B13824.202;09009 B13824.211;09445 B13824.204;09015 B13824.212;09450 B13824.206;12187 B13824.213;12267 B13824.208;13080 B13824.285;13307 B13824.188;13953 B13824.191;14229 B13824.192;13959 B13824.195;14235 B13824.196;14384 B13824.199;14476 B13824.200"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-28855) 8388608, degreeTerms% "02373 1;02379 -1;05936 -1;13080 -1;06948 -1;13307 -1;09009 -1;13953 -1;09445 -1;14229 -1;09015 -1;13959 -1;09450 -1;14235 -1;12187 -1;14384 -1;12267 -1;14476 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02373 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1212135) 67108864, degreeTerms% "02373 1;02376 -1;05959 -1;13122 -1;06961 -1;13314 -1;09015 -2;13959 -2;09450 -2;14235 -2;12187 -1;14384 -1;12267 -1;14476 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02376 B13824.184;05959 B13824.289;06961 B13824.205;09015 B13824.212;09450 B13824.206;09015 B13824.281;09450 B13824.207;12187 B13824.213;12267 B13824.208;13122 B13824.193;13314 B13824.194;13959 B13824.195;14235 B13824.196;13959 B13824.197;14235 B13824.198;14384 B13824.199;14476 B13824.200"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11959 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (197041) 16777216, degreeTerms% "11959 1;11964 -1;21561 -1;23222 -1;23245 -2;30897 -2;30978 -1;37879 -1;23248 -1;30899 -1;30980 -2;37881 -2;38013 -1;43664 -1;43739 -1;43823 -1;43845 -2;43901 -2;43952 -1;44013 -1;43847 -1;43902 -1;43953 -2;44014 -2;44074 -1;44138 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11964 B13824.214;21561 B13824.215;23222 B13824.216;23245 B13824.217;30897 B13824.218;23245 B13824.219;30897 B13824.220;30978 B13824.221;37879 B13824.222;23248 B13824.223;30899 B13824.224;30980 B13824.225;37881 B13824.226;30980 B13824.227;37881 B13824.228;38013 B13824.229;43664 B13824.230;43739 B13824.231;43823 B13824.232;43845 B13824.233;43901 B13824.234;43845 B13824.235;43901 B13824.236;43952 B13824.237;44013 B13824.238;43847 B13824.239;43902 B13824.240;43953 B13824.241;44014 B13824.242;43953 B13824.243;44014 B13824.244;44074 B13824.245;44138 B13824.246"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11959 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-101719) 8388608, degreeTerms% "11959 1;11963 -1;21671 -1;23222 -1;25097 -2;30897 -2;34760 -1;37879 -1;25100 -1;30899 -1;34761 -2;37881 -2;43647 -1;43664 -1;23584 -1;43823 -1;32447 -2;43901 -2;38640 -1;44013 -1;32449 -1;43902 -1;38642 -2;44014 -2;44101 -1;44138 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11963 B13824.214;21671 B13824.247;23222 B13824.216;25097 B13824.248;30897 B13824.218;25097 B13824.249;30897 B13824.220;34760 B13824.250;37879 B13824.222;25100 B13824.251;30899 B13824.224;34761 B13824.252;37881 B13824.226;34761 B13824.253;37881 B13824.228;43647 B13824.254;43664 B13824.230;23584 B13824.255;43823 B13824.232;32447 B13824.256;43901 B13824.234;32447 B13824.257;43901 B13824.236;38640 B13824.258;44013 B13824.238;32449 B13824.259;43902 B13824.240;38642 B13824.260;44014 B13824.242;38642 B13824.261;44014 B13824.244;44101 B13824.262;44138 B13824.246"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11959 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (3449) 2097152, degreeTerms% "11959 1;11962 -1;21968 -1;23245 -1;25097 -1;30897 -1;28105 -1;30978 -1;34760 -1;37879 -1;28121 -1;30980 -1;34761 -1;37881 -1;37854 -1;38013 -1;43647 -1;43664 -1;31644 -1;43845 -1;32447 -1;43901 -1;38374 -1;43952 -1;38640 -1;44013 -1;38376 -1;43953 -1;38642 -1;44014 -1;44045 -1;44074 -1;44101 -1;44138 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11962 B13824.290;21968 B13824.264;23245 B13824.217;25097 B13824.248;30897 B13824.218;28105 B13824.265;30978 B13824.221;34760 B13824.250;37879 B13824.222;28121 B13824.266;30980 B13824.225;34761 B13824.252;37881 B13824.226;37854 B13824.267;38013 B13824.229;43647 B13824.254;43664 B13824.230;31644 B13824.276;43845 B13824.233;32447 B13824.256;43901 B13824.234;38374 B13824.269;43952 B13824.237;38640 B13824.258;44013 B13824.238;38376 B13824.270;43953 B13824.241;38642 B13824.260;44014 B13824.242;44045 B13824.271;44074 B13824.245;44101 B13824.262;44138 B13824.246"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (3449) 2097152, degreeTerms% "11959 1;11962 -1;21968 -1;23245 -1;25097 -1;30897 -1;28105 -1;30978 -1;34760 -1;37879 -1;28121 -1;30980 -1;34761 -1;37881 -1;37854 -1;38013 -1;43647 -1;43664 -1;31644 -1;43845 -1;32447 -1;43901 -1;38374 -1;43952 -1;38640 -1;44013 -1;38376 -1;43953 -1;38642 -1;44014 -1;44045 -1;44074 -1;44101 -1;44138 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11959 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-122555) 16777216, degreeTerms% "11959 1;11961 -1;21981 -1;23248 -1;25100 -1;30899 -1;28121 -2;30980 -2;34761 -2;37881 -2;37854 -1;38013 -1;43647 -1;43664 -1;31648 -1;43847 -1;32449 -1;43902 -1;38376 -2;43953 -2;38642 -2;44014 -2;44045 -1;44074 -1;44101 -1;44138 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11961 B13824.214;21981 B13824.291;23248 B13824.223;25100 B13824.251;30899 B13824.224;28121 B13824.266;30980 B13824.225;34761 B13824.252;37881 B13824.226;28121 B13824.284;30980 B13824.227;34761 B13824.253;37881 B13824.228;37854 B13824.267;38013 B13824.229;43647 B13824.254;43664 B13824.230;31648 B13824.274;43847 B13824.239;32449 B13824.259;43902 B13824.240;38376 B13824.270;43953 B13824.241;38642 B13824.260;44014 B13824.242;38376 B13824.275;43953 B13824.243;38642 B13824.261;44014 B13824.244;44045 B13824.271;44074 B13824.245;44101 B13824.262;44138 B13824.246"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11959 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (71945) 67108864, degreeTerms% "11959 1;11960 -1;23214 -1;43739 -1;23584 -1;43823 -1;31644 -2;43845 -2;32447 -2;43901 -2;38374 -1;43952 -1;38640 -1;44013 -1;31648 -1;43847 -1;32449 -1;43902 -1;38376 -2;43953 -2;38642 -2;44014 -2;44045 -1;44074 -1;44101 -1;44138 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11960 B13824.214;23214 B13824.272;43739 B13824.231;23584 B13824.255;43823 B13824.232;31644 B13824.276;43845 B13824.233;32447 B13824.256;43901 B13824.234;31644 B13824.277;43845 B13824.235;32447 B13824.257;43901 B13824.236;38374 B13824.269;43952 B13824.237;38640 B13824.258;44013 B13824.238;31648 B13824.274;43847 B13824.239;32449 B13824.259;43902 B13824.240;38376 B13824.270;43953 B13824.241;38642 B13824.260;44014 B13824.242;38376 B13824.275;43953 B13824.243;38642 B13824.261;44014 B13824.244;44045 B13824.271;44074 B13824.245;44101 B13824.262;44138 B13824.246"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11965 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3092697) 67108864, degreeTerms% "11965 1;11969 -1;21562 -1;23228 -1;23256 -3;30908 -3;30990 -3;37890 -3;38016 -1;43665 -1;43730 -1;43824 -1;43848 -3;43903 -3;43954 -3;44015 -3;44075 -1;44139 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11969 B13824.214;21562 B13824.215;23228 B13824.216;23256 B13824.217;30908 B13824.218;23256 B13824.219;30908 B13824.220;30990 B13824.221;37890 B13824.222;23256 B13824.223;30908 B13824.224;30990 B13824.225;37890 B13824.226;30990 B13824.227;37890 B13824.228;38016 B13824.229;43665 B13824.230;43730 B13824.231;43824 B13824.232;43848 B13824.233;43903 B13824.234;43848 B13824.235;43903 B13824.236;43954 B13824.237;44015 B13824.238;43848 B13824.239;43903 B13824.240;43954 B13824.241;44015 B13824.242;43954 B13824.243;44015 B13824.244;44075 B13824.245;44139 B13824.246"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11965 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-422017) 8388608, degreeTerms% "11965 1;11968 -1;21681 -1;23228 -1;25122 -3;30908 -3;34777 -3;37890 -3;43648 -1;43665 -1;23585 -1;43824 -1;32455 -3;43903 -3;38648 -3;44015 -3;44102 -1;44139 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11968 B13824.214;21681 B13824.247;23228 B13824.216;25122 B13824.248;30908 B13824.218;25122 B13824.249;30908 B13824.220;34777 B13824.250;37890 B13824.222;25122 B13824.251;30908 B13824.224;34777 B13824.252;37890 B13824.226;34777 B13824.253;37890 B13824.228;43648 B13824.254;43665 B13824.230;23585 B13824.255;43824 B13824.232;32455 B13824.256;43903 B13824.234;32455 B13824.257;43903 B13824.236;38648 B13824.258;44015 B13824.238;32455 B13824.259;43903 B13824.240;38648 B13824.260;44015 B13824.242;38648 B13824.261;44015 B13824.244;44102 B13824.292;44139 B13824.246"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows13968
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows13984

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11965 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (460685) 67108864, degreeTerms% "11965 1;11967 -1;21982 -1;23256 -1;25122 -1;30908 -1;28132 -2;30990 -2;34777 -2;37890 -2;37857 -1;38016 -1;43648 -1;43665 -1;31627 -1;43848 -1;32455 -1;43903 -1;38382 -2;43954 -2;38648 -2;44015 -2;44046 -1;44075 -1;44102 -1;44139 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11967 B13824.263;21982 B13824.264;23256 B13824.217;25122 B13824.248;30908 B13824.218;28132 B13824.265;30990 B13824.221;34777 B13824.250;37890 B13824.222;28132 B13824.266;30990 B13824.225;34777 B13824.252;37890 B13824.226;37857 B13824.267;38016 B13824.229;43648 B13824.254;43665 B13824.230;31627 B13824.276;43848 B13824.233;32455 B13824.256;43903 B13824.234;38382 B13824.269;43954 B13824.237;38648 B13824.258;44015 B13824.238;38382 B13824.270;43954 B13824.241;38648 B13824.260;44015 B13824.242;44046 B13824.293;44075 B13824.245;44102 B13824.292;44139 B13824.246"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (460685) 67108864, degreeTerms% "11965 1;11967 -1;21982 -1;23256 -1;25122 -1;30908 -1;28132 -2;30990 -2;34777 -2;37890 -2;37857 -1;38016 -1;43648 -1;43665 -1;31627 -1;43848 -1;32455 -1;43903 -1;38382 -2;43954 -2;38648 -2;44015 -2;44046 -1;44075 -1;44102 -1;44139 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def row2 : WeightedRow := ⟨mkRat (460685) 67108864, degreeTerms% "11965 1;11967 -1;21982 -1;23256 -1;25122 -1;30908 -1;28132 -2;30990 -2;34777 -2;37890 -2;37857 -1;38016 -1;43648 -1;43665 -1;31627 -1;43848 -1;32455 -1;43903 -1;38382 -2;43954 -2;38648 -2;44015 -2;44046 -1;44075 -1;44102 -1;44139 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11965 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1004237) 67108864, degreeTerms% "11965 1;11966 -1;23199 -1;43730 -1;23585 -1;43824 -1;31627 -3;43848 -3;32455 -3;43903 -3;38382 -3;43954 -3;38648 -3;44015 -3;44046 -1;44075 -1;44102 -1;44139 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11966 B13824.214;23199 B13824.272;43730 B13824.231;23585 B13824.255;43824 B13824.232;31627 B13824.276;43848 B13824.233;32455 B13824.256;43903 B13824.234;31627 B13824.277;43848 B13824.235;32455 B13824.257;43903 B13824.236;38382 B13824.269;43954 B13824.237;38648 B13824.258;44015 B13824.238;31627 B13824.278;43848 B13824.239;32455 B13824.259;43903 B13824.240;38382 B13824.270;43954 B13824.241;38648 B13824.260;44015 B13824.242;38382 B13824.275;43954 B13824.243;38648 B13824.261;44015 B13824.244;44046 B13824.293;44075 B13824.245;44102 B13824.292;44139 B13824.246"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11970 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (212909) 33554432, degreeTerms% "11970 1;11975 -1;21564 -1;23229 -1;23257 -1;30909 -1;23260 -2;30910 -2;30992 -2;37891 -2;30995 -1;37893 -1;38018 -1;43667 -1;43734 -1;43826 -1;43850 -1;43904 -1;43852 -2;43905 -2;43955 -2;44016 -2;43956 -1;44017 -1;44076 -1;44140 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11975 B13824.214;21564 B13824.215;23229 B13824.216;23257 B13824.217;30909 B13824.218;23260 B13824.219;30910 B13824.220;30992 B13824.221;37891 B13824.222;23260 B13824.223;30910 B13824.224;30992 B13824.225;37891 B13824.226;30995 B13824.227;37893 B13824.228;38018 B13824.229;43667 B13824.230;43734 B13824.231;43826 B13824.232;43850 B13824.233;43904 B13824.234;43852 B13824.235;43905 B13824.236;43955 B13824.237;44016 B13824.238;43852 B13824.239;43905 B13824.240;43955 B13824.241;44016 B13824.242;43956 B13824.243;44017 B13824.244;44076 B13824.245;44140 B13824.246"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11970 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (6845) 2097152, degreeTerms% "11970 1;11974 -1;21675 -1;23229 -1;25092 -1;30909 -1;25107 -2;30910 -2;34757 -2;37891 -2;34768 -1;37893 -1;43649 -1;43667 -1;23577 -1;43826 -1;32423 -1;43904 -1;32432 -2;43905 -2;38616 -2;44016 -2;38633 -1;44017 -1;44093 -1;44140 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11974 B13824.214;21675 B13824.247;23229 B13824.216;25092 B13824.248;30909 B13824.218;25107 B13824.249;30910 B13824.220;34757 B13824.250;37891 B13824.222;25107 B13824.251;30910 B13824.224;34757 B13824.252;37891 B13824.226;34768 B13824.253;37893 B13824.228;43649 B13824.254;43667 B13824.230;23577 B13824.255;43826 B13824.232;32423 B13824.256;43904 B13824.234;32432 B13824.257;43905 B13824.236;38616 B13824.258;44016 B13824.238;32432 B13824.259;43905 B13824.240;38616 B13824.260;44016 B13824.242;38633 B13824.261;44017 B13824.244;44093 B13824.262;44140 B13824.246"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11970 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1731947) 67108864, degreeTerms% "11970 1;11973 -1;21962 -1;23257 -1;25092 -1;30909 -1;28115 -2;30992 -2;34757 -2;37891 -2;37859 -1;38018 -1;43649 -1;43667 -1;31629 -1;43850 -1;32423 -1;43904 -1;38358 -2;43955 -2;38616 -2;44016 -2;44037 -1;44076 -1;44093 -1;44140 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11973 B13824.214;21962 B13824.264;23257 B13824.217;25092 B13824.248;30909 B13824.218;28115 B13824.265;30992 B13824.221;34757 B13824.250;37891 B13824.222;28115 B13824.266;30992 B13824.225;34757 B13824.252;37891 B13824.226;37859 B13824.267;38018 B13824.229;43649 B13824.254;43667 B13824.230;31629 B13824.276;43850 B13824.233;32423 B13824.256;43904 B13824.234;38358 B13824.269;43955 B13824.237;38616 B13824.258;44016 B13824.238;38358 B13824.270;43955 B13824.241;38616 B13824.260;44016 B13824.242;44037 B13824.271;44076 B13824.245;44093 B13824.262;44140 B13824.246"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11970 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (271933) 67108864, degreeTerms% "11970 1;11972 -1;21983 -1;23260 -1;25107 -1;30910 -1;28115 -1;30992 -1;34757 -1;37891 -1;28133 -1;30995 -1;34768 -1;37893 -1;37859 -1;38018 -1;43649 -1;43667 -1;31632 -1;43852 -1;32432 -1;43905 -1;38358 -1;43955 -1;38616 -1;44016 -1;38367 -1;43956 -1;38633 -1;44017 -1;44037 -1;44076 -1;44093 -1;44140 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11972 B13824.282;21983 B13824.283;23260 B13824.219;25107 B13824.249;30910 B13824.220;28115 B13824.265;30992 B13824.221;34757 B13824.250;37891 B13824.222;28133 B13824.284;30995 B13824.227;34768 B13824.253;37893 B13824.228;37859 B13824.267;38018 B13824.229;43649 B13824.254;43667 B13824.230;31632 B13824.277;43852 B13824.235;32432 B13824.257;43905 B13824.236;38358 B13824.269;43955 B13824.237;38616 B13824.258;44016 B13824.238;38367 B13824.275;43956 B13824.243;38633 B13824.261;44017 B13824.244;44037 B13824.271;44076 B13824.245;44093 B13824.262;44140 B13824.246"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (271933) 67108864, degreeTerms% "11970 1;11972 -1;21983 -1;23260 -1;25107 -1;30910 -1;28115 -1;30992 -1;34757 -1;37891 -1;28133 -1;30995 -1;34768 -1;37893 -1;37859 -1;38018 -1;43649 -1;43667 -1;31632 -1;43852 -1;32432 -1;43905 -1;38358 -1;43955 -1;38616 -1;44016 -1;38367 -1;43956 -1;38633 -1;44017 -1;44037 -1;44076 -1;44093 -1;44140 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11970 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3128179) 33554432, degreeTerms% "11970 1;11971 -1;23201 -1;43734 -1;23577 -1;43826 -1;31629 -1;43850 -1;32423 -1;43904 -1;31632 -2;43852 -2;32432 -2;43905 -2;38358 -2;43955 -2;38616 -2;44016 -2;38367 -1;43956 -1;38633 -1;44017 -1;44037 -1;44076 -1;44093 -1;44140 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11971 B13824.214;23201 B13824.272;43734 B13824.231;23577 B13824.255;43826 B13824.232;31629 B13824.276;43850 B13824.233;32423 B13824.256;43904 B13824.234;31632 B13824.277;43852 B13824.235;32432 B13824.257;43905 B13824.236;38358 B13824.269;43955 B13824.237;38616 B13824.258;44016 B13824.238;31632 B13824.278;43852 B13824.239;32432 B13824.259;43905 B13824.240;38358 B13824.270;43955 B13824.241;38616 B13824.260;44016 B13824.242;38367 B13824.275;43956 B13824.243;38633 B13824.261;44017 B13824.244;44037 B13824.271;44076 B13824.245;44093 B13824.262;44140 B13824.246"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11976 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (2063629) 67108864, degreeTerms% "11976 1;11981 -1;21565 -1;23231 -1;23258 -2;30912 -2;30991 -1;37894 -1;23261 -1;30914 -1;30993 -2;37896 -2;38017 -1;43668 -1;43735 -1;43827 -1;43851 -2;43906 -2;43957 -1;44018 -1;43853 -1;43907 -1;43958 -2;44019 -2;44077 -1;44141 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11981 B13824.214;21565 B13824.215;23231 B13824.216;23258 B13824.217;30912 B13824.218;23258 B13824.219;30912 B13824.220;30991 B13824.221;37894 B13824.222;23261 B13824.223;30914 B13824.224;30993 B13824.225;37896 B13824.226;30993 B13824.227;37896 B13824.228;38017 B13824.229;43668 B13824.230;43735 B13824.231;43827 B13824.232;43851 B13824.233;43906 B13824.234;43851 B13824.235;43906 B13824.236;43957 B13824.237;44018 B13824.238;43853 B13824.239;43907 B13824.240;43958 B13824.241;44019 B13824.242;43958 B13824.243;44019 B13824.244;44077 B13824.245;44141 B13824.246"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11976 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-39747) 33554432, degreeTerms% "11976 1;11980 -1;21682 -1;23231 -1;25117 -2;30912 -2;34771 -1;37894 -1;25123 -1;30914 -1;34776 -2;37896 -2;43650 -1;43668 -1;23587 -1;43827 -1;32456 -2;43906 -2;38649 -1;44018 -1;32458 -1;43907 -1;38651 -2;44019 -2;44103 -1;44141 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11980 B13824.214;21682 B13824.247;23231 B13824.216;25117 B13824.248;30912 B13824.218;25117 B13824.249;30912 B13824.220;34771 B13824.250;37894 B13824.222;25123 B13824.251;30914 B13824.224;34776 B13824.252;37896 B13824.226;34776 B13824.253;37896 B13824.228;43650 B13824.254;43668 B13824.230;23587 B13824.255;43827 B13824.232;32456 B13824.256;43906 B13824.234;32456 B13824.257;43906 B13824.236;38649 B13824.258;44018 B13824.238;32458 B13824.259;43907 B13824.240;38651 B13824.260;44019 B13824.242;38651 B13824.261;44019 B13824.244;44103 B13824.292;44141 B13824.246"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11976 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-25801) 33554432, degreeTerms% "11976 1;11979 -1;21969 -1;23258 -1;25117 -1;30912 -1;28106 -1;30991 -1;34771 -1;37894 -1;28122 -1;30993 -1;34776 -1;37896 -1;37858 -1;38017 -1;43650 -1;43668 -1;31630 -1;43851 -1;32456 -1;43906 -1;38383 -1;43957 -1;38649 -1;44018 -1;38385 -1;43958 -1;38651 -1;44019 -1;44047 -1;44077 -1;44103 -1;44141 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11979 B13824.290;21969 B13824.264;23258 B13824.217;25117 B13824.248;30912 B13824.218;28106 B13824.265;30991 B13824.221;34771 B13824.250;37894 B13824.222;28122 B13824.266;30993 B13824.225;34776 B13824.252;37896 B13824.226;37858 B13824.267;38017 B13824.229;43650 B13824.254;43668 B13824.230;31630 B13824.276;43851 B13824.233;32456 B13824.256;43906 B13824.234;38383 B13824.269;43957 B13824.237;38649 B13824.258;44018 B13824.238;38385 B13824.270;43958 B13824.241;38651 B13824.260;44019 B13824.242;44047 B13824.293;44077 B13824.245;44103 B13824.292;44141 B13824.246"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-25801) 33554432, degreeTerms% "11976 1;11979 -1;21969 -1;23258 -1;25117 -1;30912 -1;28106 -1;30991 -1;34771 -1;37894 -1;28122 -1;30993 -1;34776 -1;37896 -1;37858 -1;38017 -1;43650 -1;43668 -1;31630 -1;43851 -1;32456 -1;43906 -1;38383 -1;43957 -1;38649 -1;44018 -1;38385 -1;43958 -1;38651 -1;44019 -1;44047 -1;44077 -1;44103 -1;44141 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11976 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (31543) 16777216, degreeTerms% "11976 1;11978 -1;21984 -1;23261 -1;25123 -1;30914 -1;28122 -2;30993 -2;34776 -2;37896 -2;37858 -1;38017 -1;43650 -1;43668 -1;31634 -1;43853 -1;32458 -1;43907 -1;38385 -2;43958 -2;38651 -2;44019 -2;44047 -1;44077 -1;44103 -1;44141 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11978 B13824.214;21984 B13824.291;23261 B13824.223;25123 B13824.251;30914 B13824.224;28122 B13824.266;30993 B13824.225;34776 B13824.252;37896 B13824.226;28122 B13824.284;30993 B13824.227;34776 B13824.253;37896 B13824.228;37858 B13824.267;38017 B13824.229;43650 B13824.254;43668 B13824.230;31634 B13824.278;43853 B13824.239;32458 B13824.259;43907 B13824.240;38385 B13824.270;43958 B13824.241;38651 B13824.260;44019 B13824.242;38385 B13824.275;43958 B13824.243;38651 B13824.261;44019 B13824.244;44047 B13824.293;44077 B13824.245;44103 B13824.292;44141 B13824.246"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11976 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (138107) 33554432, degreeTerms% "11976 1;11977 -1;23203 -1;43735 -1;23587 -1;43827 -1;31630 -2;43851 -2;32456 -2;43906 -2;38383 -1;43957 -1;38649 -1;44018 -1;31634 -1;43853 -1;32458 -1;43907 -1;38385 -2;43958 -2;38651 -2;44019 -2;44047 -1;44077 -1;44103 -1;44141 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11977 B13824.214;23203 B13824.272;43735 B13824.231;23587 B13824.255;43827 B13824.232;31630 B13824.276;43851 B13824.233;32456 B13824.256;43906 B13824.234;31630 B13824.277;43851 B13824.235;32456 B13824.257;43906 B13824.236;38383 B13824.269;43957 B13824.237;38649 B13824.258;44018 B13824.238;31634 B13824.278;43853 B13824.239;32458 B13824.259;43907 B13824.240;38385 B13824.270;43958 B13824.241;38651 B13824.260;44019 B13824.242;38385 B13824.275;43958 B13824.243;38651 B13824.261;44019 B13824.244;44047 B13824.293;44077 B13824.245;44103 B13824.292;44141 B13824.246"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows13984
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14000

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00683 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-539465) 8388608, degreeTerms% "00683 1;00687 -1;02287 -1;03281 -1;03350 -2;03648 -2;03713 -1;03763 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00687 B13824.294;02287 B13824.295;03281 B13824.296;03350 B13824.297;03648 B13824.298;03350 B13824.299;03648 B13824.300;03713 B13824.301;03763 B13824.302"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00683 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1978923) 67108864, degreeTerms% "00683 1;00690 -1;02283 -1;03281 -1;03341 -2;03648 -2;03705 -1;03763 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00690 B13824.294;02283 B13824.184;03281 B13824.296;03341 B13824.303;03648 B13824.298;03341 B13824.304;03648 B13824.300;03705 B13824.305;03763 B13824.302"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00683 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-298517) 16777216, degreeTerms% "00683 1;00684 -1;02394 -1;03350 -1;03341 -1;03648 -1;03511 -1;03713 -1;03705 -1;03763 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00684 B13824.306;02394 B13824.307;03341 B13824.303;03350 B13824.297;03648 B13824.298;03511 B13824.308;03705 B13824.305;03713 B13824.301;03763 B13824.302"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-298517) 16777216, degreeTerms% "00683 1;00684 -1;02394 -1;03350 -1;03341 -1;03648 -1;03511 -1;03713 -1;03705 -1;03763 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02277 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2241757) 67108864, degreeTerms% "02277 1;02278 -1;11987 -1;12472 -1;13031 -1;13190 -1;13056 -2;13234 -2;13827 -2;14103 -2;13896 -1;14172 -1;14328 -1;14420 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02278 B13824.184;11987 B13824.185;12472 B13824.309;13031 B13824.187;13190 B13824.188;13056 B13824.189;13234 B13824.190;13827 B13824.191;14103 B13824.192;13056 B13824.193;13234 B13824.194;13827 B13824.195;14103 B13824.196;13896 B13824.197;14172 B13824.198;14328 B13824.199;14420 B13824.200"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02277 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-883685) 67108864, degreeTerms% "02277 1;02288 -1;04643 -1;12472 -1;06812 -1;13190 -1;06856 -2;13234 -2;09359 -2;14103 -2;09403 -1;14172 -1;12236 -1;14420 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02288 B13824.184;04643 B13824.310;06812 B13824.202;06856 B13824.203;09359 B13824.204;06856 B13824.205;09359 B13824.206;09403 B13824.207;12236 B13824.208;12472 B13824.309;13190 B13824.188;13234 B13824.190;14103 B13824.192;13234 B13824.194;14103 B13824.196;14172 B13824.198;14420 B13824.200"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02277 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (26213) 67108864, degreeTerms% "02277 1;02284 -1;05885 -1;13031 -1;06812 -1;13190 -1;08909 -2;13827 -2;09359 -2;14103 -2;12138 -1;14328 -1;12236 -1;14420 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02284 B13824.184;05885 B13824.210;06812 B13824.202;08909 B13824.211;09359 B13824.204;08909 B13824.212;09359 B13824.206;12138 B13824.213;12236 B13824.208;13031 B13824.187;13190 B13824.188;13827 B13824.191;14103 B13824.192;13827 B13824.195;14103 B13824.196;14328 B13824.199;14420 B13824.200"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02277 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (105969) 67108864, degreeTerms% "02277 1;02280 -1;05906 -1;13056 -1;06856 -1;13234 -1;08909 -1;13827 -1;09359 -1;14103 -1;08971 -1;13896 -1;09403 -1;14172 -1;12138 -1;14328 -1;12236 -1;14420 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02280 B13824.279;05906 B13824.280;06856 B13824.203;08909 B13824.211;09359 B13824.204;08971 B13824.281;09403 B13824.207;12138 B13824.213;12236 B13824.208;13056 B13824.189;13234 B13824.190;13827 B13824.191;14103 B13824.192;13896 B13824.197;14172 B13824.198;14328 B13824.199;14420 B13824.200"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (105969) 67108864, degreeTerms% "02277 1;02280 -1;05906 -1;13056 -1;06856 -1;13234 -1;08909 -1;13827 -1;09359 -1;14103 -1;08971 -1;13896 -1;09403 -1;14172 -1;12138 -1;14328 -1;12236 -1;14420 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11982 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-4361113) 67108864, degreeTerms% "11982 1;11987 -1;21566 -1;23232 -1;23262 -1;30915 -1;23276 -2;30921 -2;31001 -2;37897 -2;31016 -1;37911 -1;38023 -1;43672 -1;43743 -1;43828 -1;43854 -1;43908 -1;43857 -2;43912 -2;43959 -2;44020 -2;43965 -1;44026 -1;44078 -1;44142 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11987 B13824.214;21566 B13824.215;23232 B13824.216;23262 B13824.217;30915 B13824.218;23276 B13824.219;30921 B13824.220;31001 B13824.221;37897 B13824.222;23276 B13824.223;30921 B13824.224;31001 B13824.225;37897 B13824.226;31016 B13824.227;37911 B13824.228;38023 B13824.229;43672 B13824.230;43743 B13824.231;43828 B13824.232;43854 B13824.233;43908 B13824.234;43857 B13824.311;43912 B13824.236;43959 B13824.237;44020 B13824.238;43857 B13824.312;43912 B13824.240;43959 B13824.241;44020 B13824.242;43965 B13824.243;44026 B13824.244;44078 B13824.245;44142 B13824.246"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11982 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (339591) 33554432, degreeTerms% "11982 1;11986 -1;21672 -1;23232 -1;25086 -1;30915 -1;25101 -2;30921 -2;34750 -2;37897 -2;34763 -1;37911 -1;43651 -1;43672 -1;23574 -1;43828 -1;32418 -1;43908 -1;32427 -2;43912 -2;38610 -2;44020 -2;38630 -1;44026 -1;44089 -1;44142 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11986 B13824.214;21672 B13824.247;23232 B13824.216;25086 B13824.248;30915 B13824.218;25101 B13824.249;30921 B13824.220;34750 B13824.250;37897 B13824.222;25101 B13824.251;30921 B13824.224;34750 B13824.252;37897 B13824.226;34763 B13824.253;37911 B13824.228;43651 B13824.254;43672 B13824.230;23574 B13824.255;43828 B13824.232;32418 B13824.256;43908 B13824.234;32427 B13824.257;43912 B13824.236;38610 B13824.258;44020 B13824.238;32427 B13824.259;43912 B13824.240;38610 B13824.260;44020 B13824.242;38630 B13824.261;44026 B13824.244;44089 B13824.262;44142 B13824.246"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11982 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-338997) 67108864, degreeTerms% "11982 1;11985 -1;21958 -1;23262 -1;25086 -1;30915 -1;28108 -2;31001 -2;34750 -2;37897 -2;37867 -1;38023 -1;43651 -1;43672 -1;31635 -1;43854 -1;32418 -1;43908 -1;38353 -2;43959 -2;38610 -2;44020 -2;44033 -1;44078 -1;44089 -1;44142 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11985 B13824.214;21958 B13824.264;23262 B13824.217;25086 B13824.248;30915 B13824.218;28108 B13824.265;31001 B13824.221;34750 B13824.250;37897 B13824.222;28108 B13824.266;31001 B13824.225;34750 B13824.252;37897 B13824.226;37867 B13824.267;38023 B13824.229;43651 B13824.254;43672 B13824.230;31635 B13824.268;43854 B13824.233;32418 B13824.256;43908 B13824.234;38353 B13824.269;43959 B13824.237;38610 B13824.258;44020 B13824.238;38353 B13824.270;43959 B13824.241;38610 B13824.260;44020 B13824.242;44033 B13824.271;44078 B13824.245;44089 B13824.262;44142 B13824.246"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11982 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (33077) 16777216, degreeTerms% "11982 1;11984 -1;21985 -1;23276 -1;25101 -1;30921 -1;28108 -1;31001 -1;34750 -1;37897 -1;28134 -1;31016 -1;34763 -1;37911 -1;37867 -1;38023 -1;43651 -1;43672 -1;31639 -1;43857 -1;32427 -1;43912 -1;38353 -1;43959 -1;38610 -1;44020 -1;38364 -1;43965 -1;38630 -1;44026 -1;44033 -1;44078 -1;44089 -1;44142 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11984 B13824.282;21985 B13824.283;23276 B13824.219;25101 B13824.249;30921 B13824.220;28108 B13824.265;31001 B13824.221;34750 B13824.250;37897 B13824.222;28134 B13824.284;31016 B13824.227;34763 B13824.253;37911 B13824.228;37867 B13824.267;38023 B13824.229;43651 B13824.254;43672 B13824.230;31639 B13824.273;43857 B13824.311;32427 B13824.257;43912 B13824.236;38353 B13824.269;43959 B13824.237;38610 B13824.258;44020 B13824.238;38364 B13824.275;43965 B13824.243;38630 B13824.261;44026 B13824.244;44033 B13824.271;44078 B13824.245;44089 B13824.262;44142 B13824.246"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (33077) 16777216, degreeTerms% "11982 1;11984 -1;21985 -1;23276 -1;25101 -1;30921 -1;28108 -1;31001 -1;34750 -1;37897 -1;28134 -1;31016 -1;34763 -1;37911 -1;37867 -1;38023 -1;43651 -1;43672 -1;31639 -1;43857 -1;32427 -1;43912 -1;38353 -1;43959 -1;38610 -1;44020 -1;38364 -1;43965 -1;38630 -1;44026 -1;44033 -1;44078 -1;44089 -1;44142 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11982 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-284795) 4194304, degreeTerms% "11982 1;11983 -1;23208 -1;43743 -1;23574 -1;43828 -1;31635 -1;43854 -1;32418 -1;43908 -1;31639 -2;43857 -2;32427 -2;43912 -2;38353 -2;43959 -2;38610 -2;44020 -2;38364 -1;43965 -1;38630 -1;44026 -1;44033 -1;44078 -1;44089 -1;44142 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11983 B13824.214;23208 B13824.272;43743 B13824.231;23574 B13824.255;43828 B13824.232;31635 B13824.268;43854 B13824.233;32418 B13824.256;43908 B13824.234;31639 B13824.273;43857 B13824.311;32427 B13824.257;43912 B13824.236;38353 B13824.269;43959 B13824.237;38610 B13824.258;44020 B13824.238;31639 B13824.274;43857 B13824.312;32427 B13824.259;43912 B13824.240;38353 B13824.270;43959 B13824.241;38610 B13824.260;44020 B13824.242;38364 B13824.275;43965 B13824.243;38630 B13824.261;44026 B13824.244;44033 B13824.271;44078 B13824.245;44089 B13824.262;44142 B13824.246"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00706 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1035257) 16777216, degreeTerms% "00706 1;00713 -1;02303 -1;03301 -2;03661 -1;03367 -1;03680 -2;03775 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00713 B13824.294;02303 B13824.184;03301 B13824.296;03301 B13824.303;03661 B13824.298;03367 B13824.304;03680 B13824.300;03680 B13824.305;03775 B13824.302"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14000
end
end

/- ENReplay.Batches.Degree.B0219 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows14016

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00706 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1985651) 67108864, degreeTerms% "00706 1;00709 -1;02334 -1;03301 -1;03399 -1;03661 -1;03449 -1;03680 -1;03733 -1;03775 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00709 B14016.0;02334 B14016.1;03301 B14016.2;03399 B14016.3;03661 B14016.4;03449 B14016.5;03680 B14016.6;03733 B14016.7;03775 B14016.8"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1985651) 67108864, degreeTerms% "00706 1;00709 -1;02334 -1;03301 -1;03399 -1;03661 -1;03449 -1;03680 -1;03733 -1;03775 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00706 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1127715) 33554432, degreeTerms% "00706 1;00707 -1;02411 -1;03367 -1;03449 -2;03680 -2;03733 -1;03775 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00707 B14016.9;02411 B14016.10;03367 B14016.11;03449 B14016.5;03680 B14016.6;03449 B14016.12;03680 B14016.13;03733 B14016.7;03775 B14016.8"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02293 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2075575) 67108864, degreeTerms% "02293 1;02294 -1;11993 -1;12477 -1;13035 -2;13196 -2;13834 -1;14110 -1;13063 -1;13241 -1;13840 -2;14116 -2;14334 -1;14426 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02294 B14016.14;11993 B14016.15;12477 B14016.16;13035 B14016.17;13196 B14016.18;13035 B14016.19;13196 B14016.20;13834 B14016.21;14110 B14016.22;13063 B14016.23;13241 B14016.24;13840 B14016.25;14116 B14016.26;13840 B14016.27;14116 B14016.28;14334 B14016.29;14426 B14016.30"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02293 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (354263) 67108864, degreeTerms% "02293 1;02304 -1;04648 -1;12477 -1;06818 -2;13196 -2;09365 -1;14110 -1;06863 -1;13241 -1;09370 -2;14116 -2;12241 -1;14426 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02304 B14016.14;04648 B14016.31;06818 B14016.32;06818 B14016.33;09365 B14016.34;06863 B14016.35;09370 B14016.36;09370 B14016.37;12241 B14016.38;12477 B14016.16;13196 B14016.18;13196 B14016.20;14110 B14016.22;13241 B14016.24;14116 B14016.26;14116 B14016.28;14426 B14016.30"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02293 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-270569) 67108864, degreeTerms% "02293 1;02299 -1;05889 -1;13035 -1;06818 -1;13196 -1;08916 -1;13834 -1;09365 -1;14110 -1;08922 -1;13840 -1;09370 -1;14116 -1;12144 -1;14334 -1;12241 -1;14426 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02299 B14016.39;05889 B14016.40;06818 B14016.32;08916 B14016.41;09365 B14016.34;08922 B14016.42;09370 B14016.36;12144 B14016.43;12241 B14016.38;13035 B14016.17;13196 B14016.18;13834 B14016.21;14110 B14016.22;13840 B14016.25;14116 B14016.26;14334 B14016.29;14426 B14016.30"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-270569) 67108864, degreeTerms% "02293 1;02299 -1;05889 -1;13035 -1;06818 -1;13196 -1;08916 -1;13834 -1;09365 -1;14110 -1;08922 -1;13840 -1;09370 -1;14116 -1;12144 -1;14334 -1;12241 -1;14426 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02293 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (126181) 67108864, degreeTerms% "02293 1;02296 -1;05913 -1;13063 -1;06863 -1;13241 -1;08922 -2;13840 -2;09370 -2;14116 -2;12144 -1;14334 -1;12241 -1;14426 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02296 B14016.14;05913 B14016.44;06863 B14016.35;08922 B14016.42;09370 B14016.36;08922 B14016.45;09370 B14016.37;12144 B14016.43;12241 B14016.38;13063 B14016.23;13241 B14016.24;13840 B14016.25;14116 B14016.26;13840 B14016.27;14116 B14016.28;14334 B14016.29;14426 B14016.30"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11988 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-6178393) 67108864, degreeTerms% "11988 1;11993 -1;21567 -1;23233 -1;23265 -2;30916 -2;31004 -1;37898 -1;23277 -1;30922 -1;31007 -2;37900 -2;38025 -1;43673 -1;43744 -1;43829 -1;43855 -2;43909 -2;43960 -1;44021 -1;43858 -1;43913 -1;43961 -2;44022 -2;44079 -1;44143 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11993 B14016.46;21567 B14016.47;23233 B14016.48;23265 B14016.49;30916 B14016.50;23265 B14016.51;30916 B14016.52;31004 B14016.53;37898 B14016.54;23277 B14016.55;30922 B14016.56;31007 B14016.57;37900 B14016.58;31007 B14016.59;37900 B14016.60;38025 B14016.61;43673 B14016.62;43744 B14016.63;43829 B14016.64;43855 B14016.65;43909 B14016.66;43855 B14016.67;43909 B14016.68;43960 B14016.69;44021 B14016.70;43858 B14016.71;43913 B14016.72;43961 B14016.73;44022 B14016.74;43961 B14016.75;44022 B14016.76;44079 B14016.77;44143 B14016.78"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11988 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (696393) 33554432, degreeTerms% "11988 1;11992 -1;21673 -1;23233 -1;25088 -2;30916 -2;34751 -1;37898 -1;25102 -1;30922 -1;34753 -2;37900 -2;43652 -1;43673 -1;23575 -1;43829 -1;32419 -2;43909 -2;38611 -1;44021 -1;32428 -1;43913 -1;38613 -2;44022 -2;44090 -1;44143 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11992 B14016.46;21673 B14016.79;23233 B14016.48;25088 B14016.80;30916 B14016.50;25088 B14016.81;30916 B14016.52;34751 B14016.82;37898 B14016.54;25102 B14016.83;30922 B14016.56;34753 B14016.84;37900 B14016.58;34753 B14016.85;37900 B14016.60;43652 B14016.86;43673 B14016.62;23575 B14016.87;43829 B14016.64;32419 B14016.88;43909 B14016.66;32419 B14016.89;43909 B14016.68;38611 B14016.90;44021 B14016.70;32428 B14016.91;43913 B14016.72;38613 B14016.92;44022 B14016.74;38613 B14016.93;44022 B14016.76;44090 B14016.94;44143 B14016.78"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11988 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-14211) 2097152, degreeTerms% "11988 1;11991 -1;21963 -1;23265 -1;25088 -1;30916 -1;28111 -1;31004 -1;34751 -1;37898 -1;28116 -1;31007 -1;34753 -1;37900 -1;37869 -1;38025 -1;43652 -1;43673 -1;31636 -1;43855 -1;32419 -1;43909 -1;38354 -1;43960 -1;38611 -1;44021 -1;38355 -1;43961 -1;38613 -1;44022 -1;44034 -1;44079 -1;44090 -1;44143 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11991 B14016.95;21963 B14016.96;23265 B14016.49;25088 B14016.80;30916 B14016.50;28111 B14016.97;31004 B14016.53;34751 B14016.82;37898 B14016.54;28116 B14016.98;31007 B14016.57;34753 B14016.84;37900 B14016.58;37869 B14016.99;38025 B14016.61;43652 B14016.86;43673 B14016.62;31636 B14016.100;43855 B14016.65;32419 B14016.88;43909 B14016.66;38354 B14016.101;43960 B14016.69;38611 B14016.90;44021 B14016.70;38355 B14016.102;43961 B14016.73;38613 B14016.92;44022 B14016.74;44034 B14016.103;44079 B14016.77;44090 B14016.94;44143 B14016.78"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-14211) 2097152, degreeTerms% "11988 1;11991 -1;21963 -1;23265 -1;25088 -1;30916 -1;28111 -1;31004 -1;34751 -1;37898 -1;28116 -1;31007 -1;34753 -1;37900 -1;37869 -1;38025 -1;43652 -1;43673 -1;31636 -1;43855 -1;32419 -1;43909 -1;38354 -1;43960 -1;38611 -1;44021 -1;38355 -1;43961 -1;38613 -1;44022 -1;44034 -1;44079 -1;44090 -1;44143 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11988 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (32677) 8388608, degreeTerms% "11988 1;11990 -1;21986 -1;23277 -1;25102 -1;30922 -1;28116 -2;31007 -2;34753 -2;37900 -2;37869 -1;38025 -1;43652 -1;43673 -1;31640 -1;43858 -1;32428 -1;43913 -1;38355 -2;43961 -2;38613 -2;44022 -2;44034 -1;44079 -1;44090 -1;44143 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11990 B14016.46;21986 B14016.104;23277 B14016.55;25102 B14016.83;30922 B14016.56;28116 B14016.98;31007 B14016.57;34753 B14016.84;37900 B14016.58;28116 B14016.105;31007 B14016.59;34753 B14016.85;37900 B14016.60;37869 B14016.99;38025 B14016.61;43652 B14016.86;43673 B14016.62;31640 B14016.106;43858 B14016.71;32428 B14016.91;43913 B14016.72;38355 B14016.102;43961 B14016.73;38613 B14016.92;44022 B14016.74;38355 B14016.107;43961 B14016.75;38613 B14016.93;44022 B14016.76;44034 B14016.103;44079 B14016.77;44090 B14016.94;44143 B14016.78"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11988 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-5718815) 33554432, degreeTerms% "11988 1;11989 -1;23209 -1;43744 -1;23575 -1;43829 -1;31636 -2;43855 -2;32419 -2;43909 -2;38354 -1;43960 -1;38611 -1;44021 -1;31640 -1;43858 -1;32428 -1;43913 -1;38355 -2;43961 -2;38613 -2;44022 -2;44034 -1;44079 -1;44090 -1;44143 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11989 B14016.46;23209 B14016.108;43744 B14016.63;23575 B14016.87;43829 B14016.64;31636 B14016.100;43855 B14016.65;32419 B14016.88;43909 B14016.66;31636 B14016.109;43855 B14016.67;32419 B14016.89;43909 B14016.68;38354 B14016.101;43960 B14016.69;38611 B14016.90;44021 B14016.70;31640 B14016.106;43858 B14016.71;32428 B14016.91;43913 B14016.72;38355 B14016.102;43961 B14016.73;38613 B14016.92;44022 B14016.74;38355 B14016.107;43961 B14016.75;38613 B14016.93;44022 B14016.76;44034 B14016.103;44079 B14016.77;44090 B14016.94;44143 B14016.78"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00697 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2495453) 67108864, degreeTerms% "00697 1;00700 -1;02339 -1;03296 -1;03403 -1;03657 -1;03458 -1;03675 -1;03740 -1;03771 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00700 B14016.9;02339 B14016.110;03296 B14016.111;03403 B14016.3;03657 B14016.4;03458 B14016.12;03675 B14016.13;03740 B14016.7;03771 B14016.8"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00697 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-714949) 33554432, degreeTerms% "00697 1;00709 -1;02298 -1;03296 -1;03292 -1;03657 -1;03359 -1;03675 -1;03668 -1;03771 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00709 B14016.9;02298 B14016.14;03292 B14016.2;03296 B14016.111;03657 B14016.4;03359 B14016.11;03668 B14016.6;03675 B14016.13;03771 B14016.8"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14016
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14032

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00697 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-660113) 33554432, degreeTerms% "00697 1;00703 -1;02330 -1;03403 -1;03292 -1;03657 -1;03446 -1;03740 -1;03668 -1;03771 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00703 B14016.9;02330 B14016.1;03292 B14016.2;03403 B14016.3;03657 B14016.4;03446 B14016.5;03668 B14016.6;03740 B14016.7;03771 B14016.8"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00697 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2847295) 67108864, degreeTerms% "00697 1;00698 -1;02407 -1;03458 -1;03359 -1;03675 -1;03446 -1;03740 -1;03668 -1;03771 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00698 B14016.9;02407 B14016.10;03359 B14016.11;03446 B14016.5;03668 B14016.6;03458 B14016.12;03675 B14016.13;03740 B14016.7;03771 B14016.8"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02325 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1106493) 67108864, degreeTerms% "02325 1;02326 -1;12000 -1;12487 -1;13039 -1;13221 -1;13090 -1;13268 -1;13875 -1;14151 -1;13099 -1;13282 -1;13882 -1;14158 -1;13927 -1;14203 -1;14362 -1;14454 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02326 B14016.14;12000 B14016.15;12487 B14016.16;13039 B14016.112;13221 B14016.18;13090 B14016.19;13268 B14016.20;13875 B14016.21;14151 B14016.22;13099 B14016.23;13282 B14016.24;13882 B14016.25;14158 B14016.26;13927 B14016.27;14203 B14016.28;14362 B14016.29;14454 B14016.30"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02325 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (74639) 16777216, degreeTerms% "02325 1;02340 -1;04659 -1;12487 -1;06837 -1;13221 -1;06883 -1;13268 -1;09383 -1;14151 -1;06904 -1;13282 -1;09389 -1;14158 -1;09426 -1;14203 -1;12251 -1;14454 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02340 B14016.14;04659 B14016.31;06837 B14016.32;06883 B14016.33;09383 B14016.34;06904 B14016.35;09389 B14016.36;09426 B14016.37;12251 B14016.38;12487 B14016.16;13221 B14016.18;13268 B14016.20;14151 B14016.22;13282 B14016.24;14158 B14016.26;14203 B14016.28;14454 B14016.30"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02325 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-48199) 8388608, degreeTerms% "02325 1;02335 -1;05890 -1;13039 -1;06837 -1;13221 -1;08936 -1;13875 -1;09383 -1;14151 -1;08943 -1;13882 -1;09389 -1;14158 -1;12156 -1;14362 -1;12251 -1;14454 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02335 B14016.14;05890 B14016.113;06837 B14016.32;08936 B14016.41;09383 B14016.34;08943 B14016.42;09389 B14016.36;12156 B14016.43;12251 B14016.38;13039 B14016.112;13221 B14016.18;13875 B14016.21;14151 B14016.22;13882 B14016.25;14158 B14016.26;14362 B14016.29;14454 B14016.30"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02325 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-42695) 8388608, degreeTerms% "02325 1;02331 -1;05926 -1;13090 -1;06883 -1;13268 -1;08936 -1;13875 -1;09383 -1;14151 -1;08989 -1;13927 -1;09426 -1;14203 -1;12156 -1;14362 -1;12251 -1;14454 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02331 B14016.14;05926 B14016.114;06883 B14016.33;08936 B14016.41;09383 B14016.34;08989 B14016.45;09426 B14016.37;12156 B14016.43;12251 B14016.38;13090 B14016.19;13268 B14016.20;13875 B14016.21;14151 B14016.22;13927 B14016.27;14203 B14016.28;14362 B14016.29;14454 B14016.30"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02325 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-356961) 67108864, degreeTerms% "02325 1;02328 -1;05942 -1;13099 -1;06904 -1;13282 -1;08943 -1;13882 -1;09389 -1;14158 -1;08989 -1;13927 -1;09426 -1;14203 -1;12156 -1;14362 -1;12251 -1;14454 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02328 B14016.14;05942 B14016.44;06904 B14016.35;08943 B14016.42;09389 B14016.36;08989 B14016.45;09426 B14016.37;12156 B14016.43;12251 B14016.38;13099 B14016.23;13282 B14016.24;13882 B14016.25;14158 B14016.26;13927 B14016.27;14203 B14016.28;14362 B14016.29;14454 B14016.30"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11994 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-68427) 4194304, degreeTerms% "11994 1;12000 -1;21568 -1;23235 -1;23263 -1;30918 -1;23270 -1;30924 -1;30997 -1;37901 -1;23278 -1;30927 -1;31002 -1;37903 -1;31012 -1;37914 -1;38021 -1;43676 -1;43745 -1;43830 -1;43855 -1;43910 -1;43859 -1;43914 -1;43962 -1;44023 -1;43861 -1;43916 -1;43963 -1;44024 -1;43967 -1;44028 -1;44080 -1;44144 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12000 B14016.46;21568 B14016.47;23235 B14016.48;23263 B14016.49;30918 B14016.50;23270 B14016.51;30924 B14016.52;30997 B14016.53;37901 B14016.54;23278 B14016.55;30927 B14016.56;31002 B14016.57;37903 B14016.58;31012 B14016.59;37914 B14016.60;38021 B14016.61;43676 B14016.62;43745 B14016.63;43830 B14016.64;43855 B14016.115;43910 B14016.66;43859 B14016.116;43914 B14016.68;43962 B14016.69;44023 B14016.70;43861 B14016.71;43916 B14016.72;43963 B14016.73;44024 B14016.74;43967 B14016.75;44028 B14016.76;44080 B14016.77;44144 B14016.78"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11994 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (77835) 16777216, degreeTerms% "11994 1;11999 -1;21676 -1;23235 -1;25090 -1;30918 -1;25104 -1;30924 -1;34754 -1;37901 -1;25108 -1;30927 -1;34755 -1;37903 -1;34766 -1;37914 -1;43653 -1;43676 -1;23578 -1;43830 -1;32424 -1;43910 -1;32433 -1;43914 -1;38617 -1;44023 -1;32436 -1;43916 -1;38619 -1;44024 -1;38636 -1;44028 -1;44096 -1;44144 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11999 B14016.46;21676 B14016.79;23235 B14016.48;25090 B14016.80;30918 B14016.50;25104 B14016.81;30924 B14016.52;34754 B14016.82;37901 B14016.54;25108 B14016.83;30927 B14016.56;34755 B14016.84;37903 B14016.58;34766 B14016.85;37914 B14016.60;43653 B14016.86;43676 B14016.62;23578 B14016.87;43830 B14016.64;32424 B14016.88;43910 B14016.66;32433 B14016.89;43914 B14016.68;38617 B14016.90;44023 B14016.70;32436 B14016.91;43916 B14016.72;38619 B14016.92;44024 B14016.74;38636 B14016.93;44028 B14016.76;44096 B14016.94;44144 B14016.78"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11994 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (652375) 67108864, degreeTerms% "11994 1;11998 -1;21959 -1;23263 -1;25090 -1;30918 -1;28102 -1;30997 -1;34754 -1;37901 -1;28109 -1;31002 -1;34755 -1;37903 -1;37863 -1;38021 -1;43653 -1;43676 -1;31636 -1;43855 -1;32424 -1;43910 -1;38359 -1;43962 -1;38617 -1;44023 -1;38361 -1;43963 -1;38619 -1;44024 -1;44040 -1;44080 -1;44096 -1;44144 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11998 B14016.46;21959 B14016.96;23263 B14016.49;25090 B14016.80;30918 B14016.50;28102 B14016.97;30997 B14016.53;34754 B14016.82;37901 B14016.54;28109 B14016.98;31002 B14016.57;34755 B14016.84;37903 B14016.58;37863 B14016.99;38021 B14016.61;43653 B14016.86;43676 B14016.62;31636 B14016.117;43855 B14016.115;32424 B14016.88;43910 B14016.66;38359 B14016.101;43962 B14016.69;38617 B14016.90;44023 B14016.70;38361 B14016.102;43963 B14016.73;38619 B14016.92;44024 B14016.74;44040 B14016.103;44080 B14016.77;44096 B14016.94;44144 B14016.78"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11994 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-60295) 16777216, degreeTerms% "11994 1;11997 -1;21970 -1;23270 -1;25104 -1;30924 -1;28102 -1;30997 -1;34754 -1;37901 -1;28123 -1;31012 -1;34766 -1;37914 -1;37863 -1;38021 -1;43653 -1;43676 -1;31642 -1;43859 -1;32433 -1;43914 -1;38359 -1;43962 -1;38617 -1;44023 -1;38370 -1;43967 -1;38636 -1;44028 -1;44040 -1;44080 -1;44096 -1;44144 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11997 B14016.46;21970 B14016.118;23270 B14016.51;25104 B14016.81;30924 B14016.52;28102 B14016.97;30997 B14016.53;34754 B14016.82;37901 B14016.54;28123 B14016.105;31012 B14016.59;34766 B14016.85;37914 B14016.60;37863 B14016.99;38021 B14016.61;43653 B14016.86;43676 B14016.62;31642 B14016.109;43859 B14016.116;32433 B14016.89;43914 B14016.68;38359 B14016.101;43962 B14016.69;38617 B14016.90;44023 B14016.70;38370 B14016.107;43967 B14016.75;38636 B14016.93;44028 B14016.76;44040 B14016.103;44080 B14016.77;44096 B14016.94;44144 B14016.78"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11994 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (90851) 16777216, degreeTerms% "11994 1;11996 -1;21987 -1;23278 -1;25108 -1;30927 -1;28109 -1;31002 -1;34755 -1;37903 -1;28123 -1;31012 -1;34766 -1;37914 -1;37863 -1;38021 -1;43653 -1;43676 -1;31645 -1;43861 -1;32436 -1;43916 -1;38361 -1;43963 -1;38619 -1;44024 -1;38370 -1;43967 -1;38636 -1;44028 -1;44040 -1;44080 -1;44096 -1;44144 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11996 B14016.46;21987 B14016.104;23278 B14016.55;25108 B14016.83;30927 B14016.56;28109 B14016.98;31002 B14016.57;34755 B14016.84;37903 B14016.58;28123 B14016.105;31012 B14016.59;34766 B14016.85;37914 B14016.60;37863 B14016.99;38021 B14016.61;43653 B14016.86;43676 B14016.62;31645 B14016.106;43861 B14016.71;32436 B14016.91;43916 B14016.72;38361 B14016.102;43963 B14016.73;38619 B14016.92;44024 B14016.74;38370 B14016.107;43967 B14016.75;38636 B14016.93;44028 B14016.76;44040 B14016.103;44080 B14016.77;44096 B14016.94;44144 B14016.78"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v11994 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-42969) 4194304, degreeTerms% "11994 1;11995 -1;23211 -1;43745 -1;23578 -1;43830 -1;31636 -1;43855 -1;32424 -1;43910 -1;31642 -1;43859 -1;32433 -1;43914 -1;38359 -1;43962 -1;38617 -1;44023 -1;31645 -1;43861 -1;32436 -1;43916 -1;38361 -1;43963 -1;38619 -1;44024 -1;38370 -1;43967 -1;38636 -1;44028 -1;44040 -1;44080 -1;44096 -1;44144 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "11995 B14016.46;23211 B14016.108;43745 B14016.63;23578 B14016.87;43830 B14016.64;31636 B14016.117;43855 B14016.115;32424 B14016.88;43910 B14016.66;31642 B14016.109;43859 B14016.116;32433 B14016.89;43914 B14016.68;38359 B14016.101;43962 B14016.69;38617 B14016.90;44023 B14016.70;31645 B14016.106;43861 B14016.71;32436 B14016.91;43916 B14016.72;38361 B14016.102;43963 B14016.73;38619 B14016.92;44024 B14016.74;38370 B14016.107;43967 B14016.75;38636 B14016.93;44028 B14016.76;44040 B14016.103;44080 B14016.77;44096 B14016.94;44144 B14016.78"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00718 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2362449) 16777216, degreeTerms% "00718 1;00719 -1;02356 -1;03330 -1;03416 -2;03696 -2;03692 -1;03782 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00719 B14016.9;02356 B14016.119;03416 B14016.11;03416 B14016.5;03692 B14016.6;03330 B14016.12;03696 B14016.120;03696 B14016.121;03782 B14016.8"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00718 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1108635) 4194304, degreeTerms% "00718 1;00721 -1;02352 -1;03330 -1;03412 -2;03696 -2;03689 -1;03782 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00721 B14016.9;02352 B14016.122;03412 B14016.111;03412 B14016.3;03689 B14016.4;03330 B14016.12;03696 B14016.120;03696 B14016.121;03782 B14016.8"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00718 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (150831) 8388608, degreeTerms% "00718 1;00723 -1;02348 -1;03416 -1;03412 -1;03696 -1;03326 -1;03692 -1;03689 -1;03782 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00723 B14016.123;02348 B14016.14;03326 B14016.2;03412 B14016.111;03689 B14016.4;03416 B14016.11;03692 B14016.6;03696 B14016.120;03782 B14016.8"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14032
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14048

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00718 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (150831) 8388608, degreeTerms% "00718 1;00723 -1;02348 -1;03416 -1;03412 -1;03696 -1;03326 -1;03692 -1;03689 -1;03782 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00723 B14016.123;02348 B14016.14;03326 B14016.2;03412 B14016.111;03689 B14016.4;03416 B14016.11;03692 B14016.6;03696 B14016.120;03782 B14016.8"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02346 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1361343) 67108864, degreeTerms% "02346 1;02347 -1;12006 -1;12493 -1;13052 -1;13228 -1;13095 -2;13275 -2;13889 -2;14165 -2;13921 -1;14197 -1;14369 -1;14461 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02347 B14016.14;12006 B14016.15;12493 B14016.16;13052 B14016.17;13228 B14016.18;13095 B14016.19;13275 B14016.20;13889 B14016.21;14165 B14016.22;13095 B14016.23;13275 B14016.24;13889 B14016.25;14165 B14016.26;13921 B14016.27;14197 B14016.28;14369 B14016.29;14461 B14016.30"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02346 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1292089) 67108864, degreeTerms% "02346 1;02357 -1;04665 -1;12493 -1;06850 -1;13228 -1;06890 -2;13275 -2;09396 -2;14165 -2;09420 -1;14197 -1;12257 -1;14461 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02357 B14016.14;04665 B14016.31;06850 B14016.32;06890 B14016.33;09396 B14016.34;06890 B14016.35;09396 B14016.36;09420 B14016.37;12257 B14016.38;12493 B14016.16;13228 B14016.18;13275 B14016.20;14165 B14016.22;13275 B14016.24;14165 B14016.26;14197 B14016.28;14461 B14016.30"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02346 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (199233) 67108864, degreeTerms% "02346 1;02353 -1;05902 -1;13052 -1;06850 -1;13228 -1;08957 -2;13889 -2;09396 -2;14165 -2;12169 -1;14369 -1;12257 -1;14461 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02353 B14016.14;05902 B14016.40;06850 B14016.32;08957 B14016.41;09396 B14016.34;08957 B14016.42;09396 B14016.36;12169 B14016.43;12257 B14016.38;13052 B14016.17;13228 B14016.18;13889 B14016.21;14165 B14016.22;13889 B14016.25;14165 B14016.26;14369 B14016.29;14461 B14016.30"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02346 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-470145) 67108864, degreeTerms% "02346 1;02349 -1;05931 -1;13095 -1;06890 -1;13275 -1;08957 -1;13889 -1;09396 -1;14165 -1;08983 -1;13921 -1;09420 -1;14197 -1;12169 -1;14369 -1;12257 -1;14461 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02349 B14016.124;05931 B14016.114;06890 B14016.33;08957 B14016.41;09396 B14016.34;08983 B14016.45;09420 B14016.37;12169 B14016.43;12257 B14016.38;13095 B14016.19;13275 B14016.20;13889 B14016.21;14165 B14016.22;13921 B14016.27;14197 B14016.28;14369 B14016.29;14461 B14016.30"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-470145) 67108864, degreeTerms% "02346 1;02349 -1;05931 -1;13095 -1;06890 -1;13275 -1;08957 -1;13889 -1;09396 -1;14165 -1;08983 -1;13921 -1;09420 -1;14197 -1;12169 -1;14369 -1;12257 -1;14461 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12001 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1713183) 67108864, degreeTerms% "12001 1;12006 -1;21569 -1;23236 -1;23266 -1;30920 -1;23271 -2;30925 -2;31005 -2;37905 -2;31000 -1;37912 -1;38022 -1;43677 -1;43746 -1;43831 -1;43856 -1;43911 -1;43860 -2;43915 -2;43964 -2;44025 -2;43966 -1;44027 -1;44081 -1;44145 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12006 B14016.46;21569 B14016.47;23236 B14016.48;23266 B14016.49;30920 B14016.50;23271 B14016.125;30925 B14016.52;31005 B14016.53;37905 B14016.54;23271 B14016.126;30925 B14016.56;31005 B14016.57;37905 B14016.58;31000 B14016.59;37912 B14016.60;38022 B14016.127;43677 B14016.62;43746 B14016.63;43831 B14016.64;43856 B14016.115;43911 B14016.66;43860 B14016.128;43915 B14016.68;43964 B14016.69;44025 B14016.70;43860 B14016.129;43915 B14016.72;43964 B14016.73;44025 B14016.74;43966 B14016.75;44027 B14016.76;44081 B14016.77;44145 B14016.78"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12001 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (281931) 33554432, degreeTerms% "12001 1;12005 -1;21677 -1;23236 -1;25093 -1;30920 -1;25105 -2;30925 -2;34756 -2;37905 -2;34765 -1;37912 -1;43654 -1;43677 -1;23579 -1;43831 -1;32426 -1;43911 -1;32434 -2;43915 -2;38621 -2;44025 -2;38634 -1;44027 -1;44097 -1;44145 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12005 B14016.46;21677 B14016.79;23236 B14016.48;25093 B14016.80;30920 B14016.50;25105 B14016.81;30925 B14016.52;34756 B14016.82;37905 B14016.54;25105 B14016.83;30925 B14016.56;34756 B14016.84;37905 B14016.58;34765 B14016.85;37912 B14016.60;43654 B14016.86;43677 B14016.62;23579 B14016.87;43831 B14016.64;32426 B14016.88;43911 B14016.66;32434 B14016.89;43915 B14016.68;38621 B14016.90;44025 B14016.70;32434 B14016.91;43915 B14016.72;38621 B14016.92;44025 B14016.74;38634 B14016.93;44027 B14016.76;44097 B14016.94;44145 B14016.78"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12001 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-59603) 8388608, degreeTerms% "12001 1;12004 -1;21964 -1;23266 -1;25093 -1;30920 -1;28112 -2;31005 -2;34756 -2;37905 -2;37865 -1;38022 -1;43654 -1;43677 -1;31638 -1;43856 -1;32426 -1;43911 -1;38363 -2;43964 -2;38621 -2;44025 -2;44041 -1;44081 -1;44097 -1;44145 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12004 B14016.46;21964 B14016.96;23266 B14016.49;25093 B14016.80;30920 B14016.50;28112 B14016.97;31005 B14016.53;34756 B14016.82;37905 B14016.54;28112 B14016.98;31005 B14016.57;34756 B14016.84;37905 B14016.58;37865 B14016.130;38022 B14016.127;43654 B14016.86;43677 B14016.62;31638 B14016.100;43856 B14016.115;32426 B14016.88;43911 B14016.66;38363 B14016.101;43964 B14016.69;38621 B14016.90;44025 B14016.70;38363 B14016.102;43964 B14016.73;38621 B14016.92;44025 B14016.74;44041 B14016.103;44081 B14016.77;44097 B14016.94;44145 B14016.78"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12001 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-65857) 8388608, degreeTerms% "12001 1;12003 -1;21971 -1;23271 -1;25105 -1;30925 -1;28112 -1;31005 -1;34756 -1;37905 -1;28107 -1;31000 -1;34765 -1;37912 -1;37865 -1;38022 -1;43654 -1;43677 -1;31643 -1;43860 -1;32434 -1;43915 -1;38363 -1;43964 -1;38621 -1;44025 -1;38368 -1;43966 -1;38634 -1;44027 -1;44041 -1;44081 -1;44097 -1;44145 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12003 B14016.131;21971 B14016.132;23271 B14016.125;25105 B14016.81;30925 B14016.52;28112 B14016.97;31005 B14016.53;34756 B14016.82;37905 B14016.54;28107 B14016.105;31000 B14016.59;34765 B14016.85;37912 B14016.60;37865 B14016.130;38022 B14016.127;43654 B14016.86;43677 B14016.62;31643 B14016.109;43860 B14016.128;32434 B14016.89;43915 B14016.68;38363 B14016.101;43964 B14016.69;38621 B14016.90;44025 B14016.70;38368 B14016.107;43966 B14016.75;38634 B14016.93;44027 B14016.76;44041 B14016.103;44081 B14016.77;44097 B14016.94;44145 B14016.78"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-65857) 8388608, degreeTerms% "12001 1;12003 -1;21971 -1;23271 -1;25105 -1;30925 -1;28112 -1;31005 -1;34756 -1;37905 -1;28107 -1;31000 -1;34765 -1;37912 -1;37865 -1;38022 -1;43654 -1;43677 -1;31643 -1;43860 -1;32434 -1;43915 -1;38363 -1;43964 -1;38621 -1;44025 -1;38368 -1;43966 -1;38634 -1;44027 -1;44041 -1;44081 -1;44097 -1;44145 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12001 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-403497) 8388608, degreeTerms% "12001 1;12002 -1;23212 -1;43746 -1;23579 -1;43831 -1;31638 -1;43856 -1;32426 -1;43911 -1;31643 -2;43860 -2;32434 -2;43915 -2;38363 -2;43964 -2;38621 -2;44025 -2;38368 -1;43966 -1;38634 -1;44027 -1;44041 -1;44081 -1;44097 -1;44145 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12002 B14016.46;23212 B14016.108;43746 B14016.63;23579 B14016.87;43831 B14016.64;31638 B14016.100;43856 B14016.115;32426 B14016.88;43911 B14016.66;31643 B14016.109;43860 B14016.128;32434 B14016.89;43915 B14016.68;38363 B14016.101;43964 B14016.69;38621 B14016.90;44025 B14016.70;31643 B14016.106;43860 B14016.129;32434 B14016.91;43915 B14016.72;38363 B14016.102;43964 B14016.73;38621 B14016.92;44025 B14016.74;38368 B14016.107;43966 B14016.75;38634 B14016.93;44027 B14016.76;44041 B14016.103;44081 B14016.77;44097 B14016.94;44145 B14016.78"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00678 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-5309689) 67108864, degreeTerms% "00678 1;00679 -1;02399 -1;03345 -2;03645 -1;03515 -1;03708 -2;03760 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00679 B14016.9;02399 B14016.10;03345 B14016.11;03345 B14016.5;03645 B14016.6;03515 B14016.12;03708 B14016.13;03708 B14016.7;03760 B14016.133"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00678 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-87411) 33554432, degreeTerms% "00678 1;00684 -1;02279 -1;03345 -1;03277 -1;03645 -1;03338 -1;03708 -1;03642 -1;03760 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00684 B14016.123;02279 B14016.14;03277 B14016.2;03338 B14016.111;03642 B14016.134;03345 B14016.11;03645 B14016.6;03708 B14016.13;03760 B14016.133"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-87411) 33554432, degreeTerms% "00678 1;00684 -1;02279 -1;03345 -1;03277 -1;03645 -1;03338 -1;03708 -1;03642 -1;03760 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00678 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3968169) 67108864, degreeTerms% "00678 1;00681 -1;02391 -1;03515 -1;03338 -2;03708 -2;03642 -1;03760 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00681 B14016.9;02391 B14016.110;03338 B14016.111;03338 B14016.3;03642 B14016.134;03515 B14016.12;03708 B14016.13;03708 B14016.7;03760 B14016.133"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14048
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14064

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02389 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-377913) 67108864, degreeTerms% "02389 1;02390 -1;12012 -1;12507 -1;13060 -2;13364 -2;14026 -1;14302 -1;13136 -1;13384 -1;14039 -2;14315 -2;14390 -1;14482 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02390 B14016.14;12012 B14016.15;12507 B14016.16;13060 B14016.112;13364 B14016.18;13060 B14016.135;13364 B14016.20;14026 B14016.21;14302 B14016.22;13136 B14016.23;13384 B14016.24;14039 B14016.25;14315 B14016.26;14039 B14016.27;14315 B14016.28;14390 B14016.29;14482 B14016.30"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02389 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-714663) 67108864, degreeTerms% "02389 1;02400 -1;04685 -1;12507 -1;06967 -2;13364 -2;09457 -1;14302 -1;07006 -1;13384 -1;09469 -2;14315 -2;12272 -1;14482 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02400 B14016.14;04685 B14016.31;06967 B14016.32;06967 B14016.33;09457 B14016.34;07006 B14016.35;09469 B14016.36;09469 B14016.37;12272 B14016.38;12507 B14016.16;13364 B14016.18;13364 B14016.20;14302 B14016.22;13384 B14016.24;14315 B14016.26;14315 B14016.28;14482 B14016.30"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02389 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (194631) 67108864, degreeTerms% "02389 1;02395 -1;05907 -1;13060 -1;06967 -1;13364 -1;09029 -1;14026 -1;09457 -1;14302 -1;09049 -1;14039 -1;09469 -1;14315 -1;12199 -1;14390 -1;12272 -1;14482 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02395 B14016.39;05907 B14016.113;06967 B14016.32;09029 B14016.41;09457 B14016.34;09049 B14016.42;09469 B14016.36;12199 B14016.43;12272 B14016.38;13060 B14016.112;13364 B14016.18;14026 B14016.21;14302 B14016.22;14039 B14016.25;14315 B14016.26;14390 B14016.29;14482 B14016.30"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (194631) 67108864, degreeTerms% "02389 1;02395 -1;05907 -1;13060 -1;06967 -1;13364 -1;09029 -1;14026 -1;09457 -1;14302 -1;09049 -1;14039 -1;09469 -1;14315 -1;12199 -1;14390 -1;12272 -1;14482 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02389 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-571453) 67108864, degreeTerms% "02389 1;02392 -1;05965 -1;13136 -1;07006 -1;13384 -1;09049 -2;14039 -2;09469 -2;14315 -2;12199 -1;14390 -1;12272 -1;14482 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02392 B14016.14;05965 B14016.44;07006 B14016.35;09049 B14016.42;09469 B14016.36;09049 B14016.45;09469 B14016.37;12199 B14016.43;12272 B14016.38;13136 B14016.23;13384 B14016.24;14039 B14016.25;14315 B14016.26;14039 B14016.27;14315 B14016.28;14390 B14016.29;14482 B14016.30"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12007 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1558665) 67108864, degreeTerms% "12007 1;12012 -1;21570 -1;23239 -1;23267 -2;30932 -2;30996 -1;37915 -1;23279 -1;30938 -1;31008 -2;37922 -2;38019 -1;43678 -1;43747 -1;43832 -1;43857 -2;43917 -2;43968 -1;44029 -1;43862 -1;43920 -1;43970 -2;44031 -2;44082 -1;44146 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12012 B14016.46;21570 B14016.47;23239 B14016.48;23267 B14016.49;30932 B14016.50;23267 B14016.51;30932 B14016.52;30996 B14016.53;37915 B14016.54;23279 B14016.55;30938 B14016.56;31008 B14016.57;37922 B14016.58;31008 B14016.59;37922 B14016.60;38019 B14016.61;43678 B14016.62;43747 B14016.63;43832 B14016.64;43857 B14016.115;43917 B14016.66;43857 B14016.116;43917 B14016.68;43968 B14016.69;44029 B14016.70;43862 B14016.136;43920 B14016.72;43970 B14016.73;44031 B14016.74;43970 B14016.75;44031 B14016.76;44082 B14016.77;44146 B14016.78"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12007 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-586595) 33554432, degreeTerms% "12007 1;12011 -1;21683 -1;23239 -1;25114 -2;30932 -2;34769 -1;37915 -1;25124 -1;30938 -1;34772 -2;37922 -2;43655 -1;43678 -1;23588 -1;43832 -1;32459 -2;43917 -2;38652 -1;44029 -1;32465 -1;43920 -1;38659 -2;44031 -2;44104 -1;44146 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12011 B14016.46;21683 B14016.79;23239 B14016.48;25114 B14016.80;30932 B14016.50;25114 B14016.81;30932 B14016.52;34769 B14016.82;37915 B14016.54;25124 B14016.83;30938 B14016.56;34772 B14016.84;37922 B14016.58;34772 B14016.85;37922 B14016.60;43655 B14016.86;43678 B14016.62;23588 B14016.87;43832 B14016.64;32459 B14016.88;43917 B14016.66;32459 B14016.89;43917 B14016.68;38652 B14016.90;44029 B14016.70;32465 B14016.91;43920 B14016.72;38659 B14016.92;44031 B14016.74;38659 B14016.93;44031 B14016.76;44104 B14016.137;44146 B14016.78"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12007 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-14107) 4194304, degreeTerms% "12007 1;12010 -1;21965 -1;23267 -1;25114 -1;30932 -1;28101 -1;30996 -1;34769 -1;37915 -1;28117 -1;31008 -1;34772 -1;37922 -1;37861 -1;38019 -1;43655 -1;43678 -1;31639 -1;43857 -1;32459 -1;43917 -1;38386 -1;43968 -1;38652 -1;44029 -1;38393 -1;43970 -1;38659 -1;44031 -1;44048 -1;44082 -1;44104 -1;44146 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12010 B14016.95;21965 B14016.96;23267 B14016.49;25114 B14016.80;30932 B14016.50;28101 B14016.97;30996 B14016.53;34769 B14016.82;37915 B14016.54;28117 B14016.98;31008 B14016.57;34772 B14016.84;37922 B14016.58;37861 B14016.99;38019 B14016.61;43655 B14016.86;43678 B14016.62;31639 B14016.117;43857 B14016.115;32459 B14016.88;43917 B14016.66;38386 B14016.101;43968 B14016.69;38652 B14016.90;44029 B14016.70;38393 B14016.102;43970 B14016.73;38659 B14016.92;44031 B14016.74;44048 B14016.138;44082 B14016.77;44104 B14016.137;44146 B14016.78"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-14107) 4194304, degreeTerms% "12007 1;12010 -1;21965 -1;23267 -1;25114 -1;30932 -1;28101 -1;30996 -1;34769 -1;37915 -1;28117 -1;31008 -1;34772 -1;37922 -1;37861 -1;38019 -1;43655 -1;43678 -1;31639 -1;43857 -1;32459 -1;43917 -1;38386 -1;43968 -1;38652 -1;44029 -1;38393 -1;43970 -1;38659 -1;44031 -1;44048 -1;44082 -1;44104 -1;44146 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12007 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-199969) 67108864, degreeTerms% "12007 1;12009 -1;21988 -1;23279 -1;25124 -1;30938 -1;28117 -2;31008 -2;34772 -2;37922 -2;37861 -1;38019 -1;43655 -1;43678 -1;31649 -1;43862 -1;32465 -1;43920 -1;38393 -2;43970 -2;38659 -2;44031 -2;44048 -1;44082 -1;44104 -1;44146 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12009 B14016.46;21988 B14016.104;23279 B14016.55;25124 B14016.83;30938 B14016.56;28117 B14016.98;31008 B14016.57;34772 B14016.84;37922 B14016.58;28117 B14016.105;31008 B14016.59;34772 B14016.85;37922 B14016.60;37861 B14016.99;38019 B14016.61;43655 B14016.86;43678 B14016.62;31649 B14016.106;43862 B14016.136;32465 B14016.91;43920 B14016.72;38393 B14016.102;43970 B14016.73;38659 B14016.92;44031 B14016.74;38393 B14016.107;43970 B14016.75;38659 B14016.93;44031 B14016.76;44048 B14016.138;44082 B14016.77;44104 B14016.137;44146 B14016.78"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12007 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-288379) 33554432, degreeTerms% "12007 1;12008 -1;23215 -1;43747 -1;23588 -1;43832 -1;31639 -2;43857 -2;32459 -2;43917 -2;38386 -1;43968 -1;38652 -1;44029 -1;31649 -1;43862 -1;32465 -1;43920 -1;38393 -2;43970 -2;38659 -2;44031 -2;44048 -1;44082 -1;44104 -1;44146 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12008 B14016.46;23215 B14016.108;43747 B14016.63;23588 B14016.87;43832 B14016.64;31639 B14016.117;43857 B14016.115;32459 B14016.88;43917 B14016.66;31639 B14016.139;43857 B14016.116;32459 B14016.89;43917 B14016.68;38386 B14016.101;43968 B14016.69;38652 B14016.90;44029 B14016.70;31649 B14016.106;43862 B14016.136;32465 B14016.91;43920 B14016.72;38393 B14016.102;43970 B14016.73;38659 B14016.92;44031 B14016.74;38393 B14016.107;43970 B14016.75;38659 B14016.93;44031 B14016.76;44048 B14016.138;44082 B14016.77;44104 B14016.137;44146 B14016.78"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00694 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2004139) 33554432, degreeTerms% "00694 1;00695 -1;02415 -1;03363 -1;03453 -2;03671 -2;03736 -1;03768 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00695 B14016.9;02415 B14016.10;03363 B14016.11;03453 B14016.5;03671 B14016.6;03453 B14016.12;03671 B14016.13;03736 B14016.7;03768 B14016.133"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00694 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1188133) 67108864, degreeTerms% "00694 1;00707 -1;02295 -1;03363 -1;03289 -2;03671 -2;03654 -1;03768 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00707 B14016.9;02295 B14016.14;03289 B14016.2;03289 B14016.111;03654 B14016.134;03363 B14016.11;03671 B14016.6;03671 B14016.13;03768 B14016.133"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00694 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1288977) 67108864, degreeTerms% "00694 1;00698 -1;02327 -1;03453 -1;03289 -1;03671 -1;03396 -1;03736 -1;03654 -1;03768 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00698 B14016.0;02327 B14016.1;03289 B14016.2;03396 B14016.3;03654 B14016.134;03453 B14016.5;03671 B14016.6;03736 B14016.7;03768 B14016.133"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1288977) 67108864, degreeTerms% "00694 1;00698 -1;02327 -1;03453 -1;03289 -1;03671 -1;03396 -1;03736 -1;03654 -1;03768 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02405 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-247083) 2097152, degreeTerms% "02405 1;02406 -1;12018 -1;12512 -1;13066 -1;13371 -1;13103 -2;13377 -2;14032 -2;14308 -2;14046 -1;14322 -1;14395 -1;14487 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02406 B14016.14;12018 B14016.15;12512 B14016.16;13066 B14016.112;13371 B14016.18;13103 B14016.135;13377 B14016.20;14032 B14016.21;14308 B14016.22;13103 B14016.140;13377 B14016.24;14032 B14016.25;14308 B14016.26;14046 B14016.27;14322 B14016.28;14395 B14016.29;14487 B14016.30"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14064
end
end
end

/- ENReplay.Batches.Degree.B0220 -/
section
/- ENReplay.Batches.Degree.B0220 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows14080

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02405 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1310341) 67108864, degreeTerms% "02405 1;02416 -1;04690 -1;12512 -1;06974 -1;13371 -1;06987 -2;13377 -2;09462 -2;14308 -2;09482 -1;14322 -1;12277 -1;14487 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02416 B14016.14;04690 B14016.31;06974 B14016.32;06987 B14016.33;09462 B14016.34;06987 B14016.35;09462 B14016.36;09482 B14016.37;12277 B14016.38;12512 B14016.16;13371 B14016.18;13377 B14016.20;14308 B14016.22;13377 B14016.24;14308 B14016.26;14322 B14016.28;14487 B14016.30"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02405 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-112129) 33554432, degreeTerms% "02405 1;02412 -1;05914 -1;13066 -1;06974 -1;13371 -1;09035 -2;14032 -2;09462 -2;14308 -2;12205 -1;14395 -1;12277 -1;14487 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02412 B14016.14;05914 B14016.113;06974 B14016.32;09035 B14016.41;09462 B14016.34;09035 B14016.42;09462 B14016.36;12205 B14016.43;12277 B14016.38;13066 B14016.112;13371 B14016.18;14032 B14016.21;14308 B14016.22;14032 B14016.25;14308 B14016.26;14395 B14016.29;14487 B14016.30"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02405 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (648263) 67108864, degreeTerms% "02405 1;02408 -1;05943 -1;13103 -1;06987 -1;13377 -1;09035 -1;14032 -1;09462 -1;14308 -1;09063 -1;14046 -1;09482 -1;14322 -1;12205 -1;14395 -1;12277 -1;14487 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02408 B14016.124;05943 B14016.141;06987 B14016.33;09035 B14016.41;09462 B14016.34;09063 B14016.45;09482 B14016.37;12205 B14016.43;12277 B14016.38;13103 B14016.135;13377 B14016.20;14032 B14016.21;14308 B14016.22;14046 B14016.27;14322 B14016.28;14395 B14016.29;14487 B14016.30"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (648263) 67108864, degreeTerms% "02405 1;02408 -1;05943 -1;13103 -1;06987 -1;13377 -1;09035 -1;14032 -1;09462 -1;14308 -1;09063 -1;14046 -1;09482 -1;14322 -1;12205 -1;14395 -1;12277 -1;14487 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12013 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-493911) 67108864, degreeTerms% "12013 1;12018 -1;21571 -1;23240 -1;23268 -1;30933 -1;23272 -2;30935 -2;30998 -2;37917 -2;31010 -1;37923 -1;38020 -1;43679 -1;43748 -1;43833 -1;43858 -1;43918 -1;43861 -2;43919 -2;43969 -2;44030 -2;43971 -1;44032 -1;44083 -1;44147 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12018 B14016.46;21571 B14016.47;23240 B14016.48;23268 B14016.49;30933 B14016.50;23272 B14016.51;30935 B14016.52;30998 B14016.53;37917 B14016.54;23272 B14016.55;30935 B14016.56;30998 B14016.57;37917 B14016.58;31010 B14016.59;37923 B14016.60;38020 B14016.61;43679 B14016.62;43748 B14016.63;43833 B14016.64;43858 B14016.115;43918 B14016.66;43861 B14016.116;43919 B14016.68;43969 B14016.69;44030 B14016.70;43861 B14016.136;43919 B14016.72;43969 B14016.73;44030 B14016.74;43971 B14016.75;44032 B14016.76;44083 B14016.77;44147 B14016.78"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12013 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (97553) 16777216, degreeTerms% "12013 1;12017 -1;21684 -1;23240 -1;25115 -1;30933 -1;25118 -2;30935 -2;34770 -2;37917 -2;34774 -1;37923 -1;43656 -1;43679 -1;23589 -1;43833 -1;32460 -1;43918 -1;32462 -2;43919 -2;38654 -2;44030 -2;38660 -1;44032 -1;44105 -1;44147 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12017 B14016.46;21684 B14016.79;23240 B14016.48;25115 B14016.80;30933 B14016.50;25118 B14016.81;30935 B14016.52;34770 B14016.82;37917 B14016.54;25118 B14016.83;30935 B14016.56;34770 B14016.84;37917 B14016.58;34774 B14016.85;37923 B14016.60;43656 B14016.86;43679 B14016.62;23589 B14016.87;43833 B14016.64;32460 B14016.88;43918 B14016.66;32462 B14016.89;43919 B14016.68;38654 B14016.90;44030 B14016.70;32462 B14016.91;43919 B14016.72;38654 B14016.92;44030 B14016.74;38660 B14016.93;44032 B14016.76;44105 B14016.137;44147 B14016.78"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12013 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-146321) 67108864, degreeTerms% "12013 1;12016 -1;21966 -1;23268 -1;25115 -1;30933 -1;28103 -2;30998 -2;34770 -2;37917 -2;37862 -1;38020 -1;43656 -1;43679 -1;31640 -1;43858 -1;32460 -1;43918 -1;38388 -2;43969 -2;38654 -2;44030 -2;44049 -1;44083 -1;44105 -1;44147 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12016 B14016.46;21966 B14016.96;23268 B14016.49;25115 B14016.80;30933 B14016.50;28103 B14016.97;30998 B14016.53;34770 B14016.82;37917 B14016.54;28103 B14016.98;30998 B14016.57;34770 B14016.84;37917 B14016.58;37862 B14016.99;38020 B14016.61;43656 B14016.86;43679 B14016.62;31640 B14016.117;43858 B14016.115;32460 B14016.88;43918 B14016.66;38388 B14016.101;43969 B14016.69;38654 B14016.90;44030 B14016.70;38388 B14016.102;43969 B14016.73;38654 B14016.92;44030 B14016.74;44049 B14016.138;44083 B14016.77;44105 B14016.137;44147 B14016.78"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12013 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-156247) 67108864, degreeTerms% "12013 1;12015 -1;21972 -1;23272 -1;25118 -1;30935 -1;28103 -1;30998 -1;34770 -1;37917 -1;28119 -1;31010 -1;34774 -1;37923 -1;37862 -1;38020 -1;43656 -1;43679 -1;31645 -1;43861 -1;32462 -1;43919 -1;38388 -1;43969 -1;38654 -1;44030 -1;38394 -1;43971 -1;38660 -1;44032 -1;44049 -1;44083 -1;44105 -1;44147 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12015 B14016.131;21972 B14016.118;23272 B14016.51;25118 B14016.81;30935 B14016.52;28103 B14016.97;30998 B14016.53;34770 B14016.82;37917 B14016.54;28119 B14016.105;31010 B14016.59;34774 B14016.85;37923 B14016.60;37862 B14016.99;38020 B14016.61;43656 B14016.86;43679 B14016.62;31645 B14016.139;43861 B14016.116;32462 B14016.89;43919 B14016.68;38388 B14016.101;43969 B14016.69;38654 B14016.90;44030 B14016.70;38394 B14016.107;43971 B14016.75;38660 B14016.93;44032 B14016.76;44049 B14016.138;44083 B14016.77;44105 B14016.137;44147 B14016.78"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-156247) 67108864, degreeTerms% "12013 1;12015 -1;21972 -1;23272 -1;25118 -1;30935 -1;28103 -1;30998 -1;34770 -1;37917 -1;28119 -1;31010 -1;34774 -1;37923 -1;37862 -1;38020 -1;43656 -1;43679 -1;31645 -1;43861 -1;32462 -1;43919 -1;38388 -1;43969 -1;38654 -1;44030 -1;38394 -1;43971 -1;38660 -1;44032 -1;44049 -1;44083 -1;44105 -1;44147 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5873, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12013 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-670895) 33554432, degreeTerms% "12013 1;12014 -1;23216 -1;43748 -1;23589 -1;43833 -1;31640 -1;43858 -1;32460 -1;43918 -1;31645 -2;43861 -2;32462 -2;43919 -2;38388 -2;43969 -2;38654 -2;44030 -2;38394 -1;43971 -1;38660 -1;44032 -1;44049 -1;44083 -1;44105 -1;44147 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12014 B14016.46;23216 B14016.108;43748 B14016.63;23589 B14016.87;43833 B14016.64;31640 B14016.117;43858 B14016.115;32460 B14016.88;43918 B14016.66;31645 B14016.139;43861 B14016.116;32462 B14016.89;43919 B14016.68;38388 B14016.101;43969 B14016.69;38654 B14016.90;44030 B14016.70;31645 B14016.142;43861 B14016.136;32462 B14016.91;43919 B14016.72;38388 B14016.102;43969 B14016.73;38654 B14016.92;44030 B14016.74;38394 B14016.107;43971 B14016.75;38660 B14016.93;44032 B14016.76;44049 B14016.138;44083 B14016.77;44105 B14016.137;44147 B14016.78"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05873.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03465 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-413737) 67108864, degreeTerms% "03465 1;03466 -1;12024 -1;13143 -1;13323 -1;14555 -1;13970 -2;14958 -2;15071 -2;15361 -2;15486 -1;15610 -1;15678 -1;15780 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03466 B14016.2;12024 B14016.143;13143 B14016.144;13323 B14016.145;14555 B14016.146;13970 B14016.147;14958 B14016.148;15071 B14016.149;15361 B14016.150;13970 B14016.151;14958 B14016.152;15071 B14016.153;15361 B14016.154;15486 B14016.155;15610 B14016.156;15678 B14016.157;15780 B14016.158"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03465 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-351673) 33554432, degreeTerms% "03465 1;03476 -1;06912 -1;13143 -1;08199 -1;14555 -1;10827 -2;14958 -2;11733 -2;15361 -2;14210 -1;15610 -1;14467 -1;15780 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03476 B14016.2;06912 B14016.159;08199 B14016.160;10827 B14016.161;11733 B14016.162;10827 B14016.163;11733 B14016.164;14210 B14016.165;14467 B14016.166;13143 B14016.144;14555 B14016.146;14958 B14016.148;15361 B14016.150;14958 B14016.152;15361 B14016.154;15610 B14016.156;15780 B14016.158"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03465 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-102599) 67108864, degreeTerms% "03465 1;03472 -1;06995 -1;13323 -1;08199 -1;14555 -1;10918 -2;15071 -2;11733 -2;15361 -2;14283 -1;15678 -1;14467 -1;15780 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03472 B14016.2;06995 B14016.167;08199 B14016.160;10918 B14016.168;11733 B14016.162;10918 B14016.169;11733 B14016.164;14283 B14016.170;14467 B14016.166;13323 B14016.145;14555 B14016.146;15071 B14016.149;15361 B14016.150;15071 B14016.153;15361 B14016.154;15678 B14016.157;15780 B14016.158"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03465 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-61441) 67108864, degreeTerms% "03465 1;03468 -1;09077 -1;13970 -1;10827 -1;14958 -1;10918 -1;15071 -1;11733 -1;15361 -1;13444 -1;15486 -1;14210 -1;15610 -1;14283 -1;15678 -1;14467 -1;15780 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03468 B14016.171;09077 B14016.172;10827 B14016.161;10918 B14016.168;11733 B14016.162;13444 B14016.173;14210 B14016.165;14283 B14016.170;14467 B14016.166;13970 B14016.147;14958 B14016.148;15071 B14016.149;15361 B14016.150;15486 B14016.155;15610 B14016.156;15678 B14016.157;15780 B14016.158"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-61441) 67108864, degreeTerms% "03465 1;03468 -1;09077 -1;13970 -1;10827 -1;14958 -1;10918 -1;15071 -1;11733 -1;15361 -1;13444 -1;15486 -1;14210 -1;15610 -1;14283 -1;15678 -1;14467 -1;15780 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12019 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-394249) 67108864, degreeTerms% "12019 1;12024 -1;21572 -1;23280 -1;23289 -1;30939 -1;23328 -2;31017 -2;31029 -2;37924 -2;31150 -1;38027 -1;38034 -1;43680 -1;43756 -1;43873 -1;43882 -1;44154 -1;43930 -2;44186 -2;44198 -2;44267 -2;44319 -1;44441 -1;44448 -1;44553 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12024 B14016.174;21572 B14016.175;23280 B14016.176;23289 B14016.177;30939 B14016.178;23328 B14016.179;31017 B14016.180;31029 B14016.181;37924 B14016.182;23328 B14016.183;31017 B14016.184;31029 B14016.185;37924 B14016.186;31150 B14016.187;38027 B14016.188;38034 B14016.189;43680 B14016.190;43756 B14016.191;43873 B14016.192;43882 B14016.193;44154 B14016.194;43930 B14016.195;44186 B14016.196;44198 B14016.197;44267 B14016.198;43930 B14016.199;44186 B14016.200;44198 B14016.201;44267 B14016.202;44319 B14016.203;44441 B14016.204;44448 B14016.205;44553 B14016.206"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14080
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14096

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12019 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1654551) 67108864, degreeTerms% "12019 1;12023 -1;21989 -1;23280 -1;25339 -1;30939 -1;28201 -2;31017 -2;35177 -2;37924 -2;37873 -1;38027 -1;43658 -1;43680 -1;32437 -1;43873 -1;35487 -1;44154 -1;40923 -2;44186 -2;41522 -2;44267 -2;44369 -1;44441 -1;44498 -1;44553 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12023 B14016.174;21989 B14016.207;23280 B14016.176;25339 B14016.208;30939 B14016.178;28201 B14016.209;31017 B14016.180;35177 B14016.210;37924 B14016.182;28201 B14016.211;31017 B14016.184;35177 B14016.212;37924 B14016.186;37873 B14016.213;38027 B14016.188;43658 B14016.214;43680 B14016.190;32437 B14016.215;43873 B14016.192;35487 B14016.216;44154 B14016.194;40923 B14016.217;44186 B14016.196;41522 B14016.218;44267 B14016.198;40923 B14016.219;44186 B14016.200;41522 B14016.220;44267 B14016.202;44369 B14016.221;44441 B14016.204;44498 B14016.222;44553 B14016.206"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12019 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-10845) 67108864, degreeTerms% "12019 1;12022 -1;22017 -1;23289 -1;25339 -1;30939 -1;28250 -2;31029 -2;35177 -2;37924 -2;37882 -1;38034 -1;43658 -1;43680 -1;32463 -1;43882 -1;35487 -1;44154 -1;40942 -2;44198 -2;41522 -2;44267 -2;44376 -1;44448 -1;44498 -1;44553 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12022 B14016.174;22017 B14016.223;23289 B14016.177;25339 B14016.208;30939 B14016.178;28250 B14016.224;31029 B14016.181;35177 B14016.210;37924 B14016.182;28250 B14016.225;31029 B14016.185;35177 B14016.212;37924 B14016.186;37882 B14016.226;38034 B14016.189;43658 B14016.214;43680 B14016.190;32463 B14016.227;43882 B14016.193;35487 B14016.216;44154 B14016.194;40942 B14016.228;44198 B14016.197;41522 B14016.218;44267 B14016.198;40942 B14016.229;44198 B14016.201;41522 B14016.220;44267 B14016.202;44376 B14016.230;44448 B14016.205;44498 B14016.222;44553 B14016.206"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12019 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-432285) 67108864, degreeTerms% "12019 1;12021 -1;22599 -1;23328 -1;28201 -1;31017 -1;28250 -1;31029 -1;35177 -1;37924 -1;30748 -1;31150 -1;37873 -1;38027 -1;37882 -1;38034 -1;43658 -1;43680 -1;38389 -1;43930 -1;40923 -1;44186 -1;40942 -1;44198 -1;41522 -1;44267 -1;44294 -1;44319 -1;44369 -1;44441 -1;44376 -1;44448 -1;44498 -1;44553 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12021 B14016.231;22599 B14016.232;23328 B14016.179;28201 B14016.209;31017 B14016.180;28250 B14016.224;31029 B14016.181;35177 B14016.210;37924 B14016.182;30748 B14016.233;31150 B14016.187;37873 B14016.213;38027 B14016.188;37882 B14016.226;38034 B14016.189;43658 B14016.214;43680 B14016.190;38389 B14016.234;43930 B14016.195;40923 B14016.217;44186 B14016.196;40942 B14016.228;44198 B14016.197;41522 B14016.218;44267 B14016.198;44294 B14016.235;44319 B14016.203;44369 B14016.221;44441 B14016.204;44376 B14016.230;44448 B14016.205;44498 B14016.222;44553 B14016.206"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-432285) 67108864, degreeTerms% "12019 1;12021 -1;22599 -1;23328 -1;28201 -1;31017 -1;28250 -1;31029 -1;35177 -1;37924 -1;30748 -1;31150 -1;37873 -1;38027 -1;37882 -1;38034 -1;43658 -1;43680 -1;38389 -1;43930 -1;40923 -1;44186 -1;40942 -1;44198 -1;41522 -1;44267 -1;44294 -1;44319 -1;44369 -1;44441 -1;44376 -1;44448 -1;44498 -1;44553 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12019 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-848249) 67108864, degreeTerms% "12019 1;12020 -1;30887 -1;43756 -1;32437 -1;43873 -1;32463 -1;43882 -1;35487 -1;44154 -1;38389 -2;43930 -2;40923 -2;44186 -2;40942 -2;44198 -2;41522 -2;44267 -2;44294 -1;44319 -1;44369 -1;44441 -1;44376 -1;44448 -1;44498 -1;44553 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12020 B14016.174;30887 B14016.236;43756 B14016.191;32437 B14016.215;43873 B14016.192;32463 B14016.227;43882 B14016.193;35487 B14016.216;44154 B14016.194;38389 B14016.234;43930 B14016.195;40923 B14016.217;44186 B14016.196;40942 B14016.228;44198 B14016.197;41522 B14016.218;44267 B14016.198;38389 B14016.237;43930 B14016.199;40923 B14016.219;44186 B14016.200;40942 B14016.229;44198 B14016.201;41522 B14016.220;44267 B14016.202;44294 B14016.235;44319 B14016.203;44369 B14016.221;44441 B14016.204;44376 B14016.230;44448 B14016.205;44498 B14016.222;44553 B14016.206"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03481 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-122201) 33554432, degreeTerms% "03481 1;03482 -1;12029 -1;13168 -2;14571 -1;13976 -2;14998 -4;15373 -2;15492 -1;15622 -2;15785 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03482 B14016.2;12029 B14016.143;13168 B14016.144;13168 B14016.145;14571 B14016.146;13976 B14016.147;14998 B14016.148;14998 B14016.238;15373 B14016.150;13976 B14016.151;14998 B14016.152;14998 B14016.239;15373 B14016.154;15492 B14016.155;15622 B14016.156;15622 B14016.157;15785 B14016.158"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03481 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-745003) 67108864, degreeTerms% "03481 1;03488 -1;06931 -1;13168 -1;08210 -1;14571 -1;10867 -2;14998 -2;11739 -2;15373 -2;14223 -1;15622 -1;14472 -1;15785 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03488 B14016.240;06931 B14016.159;08210 B14016.160;10867 B14016.161;11739 B14016.162;10867 B14016.163;11739 B14016.164;14223 B14016.165;14472 B14016.166;13168 B14016.144;14571 B14016.146;14998 B14016.148;15373 B14016.150;14998 B14016.152;15373 B14016.154;15622 B14016.156;15785 B14016.158"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-745003) 67108864, degreeTerms% "03481 1;03488 -1;06931 -1;13168 -1;08210 -1;14571 -1;10867 -2;14998 -2;11739 -2;15373 -2;14223 -1;15622 -1;14472 -1;15785 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03481 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-751521) 33554432, degreeTerms% "03481 1;03484 -1;09084 -1;13976 -1;10867 -2;14998 -2;11739 -1;15373 -1;13450 -1;15492 -1;14223 -2;15622 -2;14472 -1;15785 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03484 B14016.171;09084 B14016.172;10867 B14016.161;10867 B14016.241;11739 B14016.162;13450 B14016.173;14223 B14016.165;14223 B14016.170;14472 B14016.166;13976 B14016.147;14998 B14016.148;14998 B14016.238;15373 B14016.150;15492 B14016.155;15622 B14016.156;15622 B14016.157;15785 B14016.158"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-751521) 33554432, degreeTerms% "03481 1;03484 -1;09084 -1;13976 -1;10867 -2;14998 -2;11739 -1;15373 -1;13450 -1;15492 -1;14223 -2;15622 -2;14472 -1;15785 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12025 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-124403) 67108864, degreeTerms% "12025 1;12029 -1;21573 -1;23281 -2;30940 -1;23329 -2;31018 -4;37925 -2;31151 -1;38028 -2;43681 -1;43757 -1;43874 -2;44155 -1;43931 -2;44187 -4;44268 -2;44320 -1;44442 -2;44554 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12029 B14016.174;21573 B14016.175;23281 B14016.176;23281 B14016.177;30940 B14016.178;23329 B14016.179;31018 B14016.180;31018 B14016.181;37925 B14016.182;23329 B14016.183;31018 B14016.184;31018 B14016.185;37925 B14016.186;31151 B14016.187;38028 B14016.188;38028 B14016.189;43681 B14016.190;43757 B14016.191;43874 B14016.192;43874 B14016.193;44155 B14016.194;43931 B14016.195;44187 B14016.196;44187 B14016.197;44268 B14016.198;43931 B14016.199;44187 B14016.200;44187 B14016.201;44268 B14016.202;44320 B14016.203;44442 B14016.204;44442 B14016.205;44554 B14016.206"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12025 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-281683) 33554432, degreeTerms% "12025 1;12028 -1;21993 -1;23281 -1;25342 -1;30940 -1;28208 -2;31018 -2;35179 -2;37925 -2;37874 -1;38028 -1;43659 -1;43681 -1;32442 -1;43874 -1;35489 -1;44155 -1;40929 -2;44187 -2;41524 -2;44268 -2;44370 -1;44442 -1;44499 -1;44554 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12028 B14016.242;21993 B14016.207;23281 B14016.176;25342 B14016.208;30940 B14016.178;28208 B14016.209;31018 B14016.180;35179 B14016.210;37925 B14016.182;28208 B14016.211;31018 B14016.184;35179 B14016.212;37925 B14016.186;37874 B14016.213;38028 B14016.188;43659 B14016.214;43681 B14016.190;32442 B14016.215;43874 B14016.192;35489 B14016.216;44155 B14016.194;40929 B14016.217;44187 B14016.196;41524 B14016.218;44268 B14016.198;40929 B14016.219;44187 B14016.200;41524 B14016.220;44268 B14016.202;44370 B14016.221;44442 B14016.204;44499 B14016.222;44554 B14016.206"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-281683) 33554432, degreeTerms% "12025 1;12028 -1;21993 -1;23281 -1;25342 -1;30940 -1;28208 -2;31018 -2;35179 -2;37925 -2;37874 -1;38028 -1;43659 -1;43681 -1;32442 -1;43874 -1;35489 -1;44155 -1;40929 -2;44187 -2;41524 -2;44268 -2;44370 -1;44442 -1;44499 -1;44554 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12025 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-271105) 67108864, degreeTerms% "12025 1;12027 -1;22600 -1;23329 -1;28208 -2;31018 -2;35179 -1;37925 -1;30749 -1;31151 -1;37874 -2;38028 -2;43659 -1;43681 -1;38391 -1;43931 -1;40929 -2;44187 -2;41524 -1;44268 -1;44295 -1;44320 -1;44370 -2;44442 -2;44499 -1;44554 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12027 B14016.231;22600 B14016.232;23329 B14016.179;28208 B14016.209;31018 B14016.180;28208 B14016.224;31018 B14016.181;35179 B14016.210;37925 B14016.182;30749 B14016.233;31151 B14016.187;37874 B14016.213;38028 B14016.188;37874 B14016.226;38028 B14016.189;43659 B14016.214;43681 B14016.190;38391 B14016.234;43931 B14016.195;40929 B14016.217;44187 B14016.196;40929 B14016.243;44187 B14016.197;41524 B14016.218;44268 B14016.198;44295 B14016.235;44320 B14016.203;44370 B14016.221;44442 B14016.204;44370 B14016.230;44442 B14016.205;44499 B14016.222;44554 B14016.206"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-271105) 67108864, degreeTerms% "12025 1;12027 -1;22600 -1;23329 -1;28208 -2;31018 -2;35179 -1;37925 -1;30749 -1;31151 -1;37874 -2;38028 -2;43659 -1;43681 -1;38391 -1;43931 -1;40929 -2;44187 -2;41524 -1;44268 -1;44295 -1;44320 -1;44370 -2;44442 -2;44499 -1;44554 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12025 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3999809) 67108864, degreeTerms% "12025 1;12026 -1;30888 -1;43757 -1;32442 -2;43874 -2;35489 -1;44155 -1;38391 -2;43931 -2;40929 -4;44187 -4;41524 -2;44268 -2;44295 -1;44320 -1;44370 -2;44442 -2;44499 -1;44554 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12026 B14016.174;30888 B14016.236;43757 B14016.191;32442 B14016.215;43874 B14016.192;32442 B14016.227;43874 B14016.193;35489 B14016.216;44155 B14016.194;38391 B14016.234;43931 B14016.195;40929 B14016.217;44187 B14016.196;40929 B14016.243;44187 B14016.197;41524 B14016.218;44268 B14016.198;38391 B14016.237;43931 B14016.199;40929 B14016.219;44187 B14016.200;40929 B14016.244;44187 B14016.201;41524 B14016.220;44268 B14016.202;44295 B14016.235;44320 B14016.203;44370 B14016.221;44442 B14016.204;44370 B14016.230;44442 B14016.205;44499 B14016.222;44554 B14016.206"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14096
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14112

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12030 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1053) 8388608, degreeTerms% "12030 1;12035 -1;21574 -1;23283 -1;23291 -1;30942 -1;23331 -2;31020 -2;31031 -2;37927 -2;31153 -1;38029 -1;38036 -1;43682 -1;43750 -1;43875 -1;43883 -1;44156 -1;43932 -2;44188 -2;44199 -2;44269 -2;44321 -1;44443 -1;44449 -1;44555 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12035 B14016.174;21574 B14016.175;23283 B14016.176;23291 B14016.177;30942 B14016.178;23331 B14016.179;31020 B14016.180;31031 B14016.181;37927 B14016.182;23331 B14016.183;31020 B14016.184;31031 B14016.185;37927 B14016.186;31153 B14016.187;38029 B14016.188;38036 B14016.189;43682 B14016.190;43750 B14016.191;43875 B14016.192;43883 B14016.193;44156 B14016.194;43932 B14016.195;44188 B14016.196;44199 B14016.197;44269 B14016.198;43932 B14016.199;44188 B14016.200;44199 B14016.201;44269 B14016.202;44321 B14016.203;44443 B14016.204;44449 B14016.205;44555 B14016.206"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12030 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-622685) 33554432, degreeTerms% "12030 1;12034 -1;21994 -1;23283 -1;25345 -1;30942 -1;28209 -2;31020 -2;35182 -2;37927 -2;37875 -1;38029 -1;43660 -1;43682 -1;32439 -1;43875 -1;35491 -1;44156 -1;40931 -2;44188 -2;41529 -2;44269 -2;44371 -1;44443 -1;44500 -1;44555 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12034 B14016.174;21994 B14016.207;23283 B14016.176;25345 B14016.208;30942 B14016.178;28209 B14016.209;31020 B14016.180;35182 B14016.210;37927 B14016.182;28209 B14016.211;31020 B14016.184;35182 B14016.212;37927 B14016.186;37875 B14016.213;38029 B14016.188;43660 B14016.214;43682 B14016.190;32439 B14016.215;43875 B14016.192;35491 B14016.216;44156 B14016.194;40931 B14016.217;44188 B14016.196;41529 B14016.218;44269 B14016.198;40931 B14016.219;44188 B14016.200;41529 B14016.220;44269 B14016.202;44371 B14016.221;44443 B14016.204;44500 B14016.222;44555 B14016.206"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12030 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-122121) 4194304, degreeTerms% "12030 1;12033 -1;22018 -1;23291 -1;25345 -1;30942 -1;28251 -2;31031 -2;35182 -2;37927 -2;37883 -1;38036 -1;43660 -1;43682 -1;32453 -1;43883 -1;35491 -1;44156 -1;40947 -2;44199 -2;41529 -2;44269 -2;44377 -1;44449 -1;44500 -1;44555 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12033 B14016.174;22018 B14016.223;23291 B14016.177;25345 B14016.208;30942 B14016.178;28251 B14016.224;31031 B14016.181;35182 B14016.210;37927 B14016.182;28251 B14016.225;31031 B14016.185;35182 B14016.212;37927 B14016.186;37883 B14016.226;38036 B14016.189;43660 B14016.214;43682 B14016.190;32453 B14016.227;43883 B14016.193;35491 B14016.216;44156 B14016.194;40947 B14016.228;44199 B14016.197;41529 B14016.218;44269 B14016.198;40947 B14016.229;44199 B14016.201;41529 B14016.220;44269 B14016.202;44377 B14016.230;44449 B14016.205;44500 B14016.222;44555 B14016.206"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12030 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-550259) 67108864, degreeTerms% "12030 1;12032 -1;22601 -1;23331 -1;28209 -1;31020 -1;28251 -1;31031 -1;35182 -1;37927 -1;30750 -1;31153 -1;37875 -1;38029 -1;37883 -1;38036 -1;43660 -1;43682 -1;38380 -1;43932 -1;40931 -1;44188 -1;40947 -1;44199 -1;41529 -1;44269 -1;44296 -1;44321 -1;44371 -1;44443 -1;44377 -1;44449 -1;44500 -1;44555 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12032 B14016.231;22601 B14016.232;23331 B14016.179;28209 B14016.209;31020 B14016.180;28251 B14016.224;31031 B14016.181;35182 B14016.210;37927 B14016.182;30750 B14016.233;31153 B14016.187;37875 B14016.213;38029 B14016.188;37883 B14016.226;38036 B14016.189;43660 B14016.214;43682 B14016.190;38380 B14016.234;43932 B14016.195;40931 B14016.217;44188 B14016.196;40947 B14016.228;44199 B14016.197;41529 B14016.218;44269 B14016.198;44296 B14016.235;44321 B14016.203;44371 B14016.221;44443 B14016.204;44377 B14016.230;44449 B14016.205;44500 B14016.222;44555 B14016.206"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-550259) 67108864, degreeTerms% "12030 1;12032 -1;22601 -1;23331 -1;28209 -1;31020 -1;28251 -1;31031 -1;35182 -1;37927 -1;30750 -1;31153 -1;37875 -1;38029 -1;37883 -1;38036 -1;43660 -1;43682 -1;38380 -1;43932 -1;40931 -1;44188 -1;40947 -1;44199 -1;41529 -1;44269 -1;44296 -1;44321 -1;44371 -1;44443 -1;44377 -1;44449 -1;44500 -1;44555 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12030 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1536169) 33554432, degreeTerms% "12030 1;12031 -1;30869 -1;43750 -1;32439 -1;43875 -1;32453 -1;43883 -1;35491 -1;44156 -1;38380 -2;43932 -2;40931 -2;44188 -2;40947 -2;44199 -2;41529 -2;44269 -2;44296 -1;44321 -1;44371 -1;44443 -1;44377 -1;44449 -1;44500 -1;44555 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12031 B14016.174;30869 B14016.236;43750 B14016.191;32439 B14016.215;43875 B14016.192;32453 B14016.227;43883 B14016.193;35491 B14016.216;44156 B14016.194;38380 B14016.234;43932 B14016.195;40931 B14016.217;44188 B14016.196;40947 B14016.228;44199 B14016.197;41529 B14016.218;44269 B14016.198;38380 B14016.237;43932 B14016.199;40931 B14016.219;44188 B14016.200;40947 B14016.229;44199 B14016.201;41529 B14016.220;44269 B14016.202;44296 B14016.235;44321 B14016.203;44371 B14016.221;44443 B14016.204;44377 B14016.230;44449 B14016.205;44500 B14016.222;44555 B14016.206"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03308 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-398877) 67108864, degreeTerms% "03308 1;03309 -1;12041 -1;13149 -1;13212 -1;14545 -1;13990 -2;14901 -2;14922 -2;15273 -2;15435 -1;15528 -1;15541 -1;15717 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03309 B14016.2;12041 B14016.143;13149 B14016.144;13212 B14016.145;14545 B14016.146;13990 B14016.147;14901 B14016.245;14922 B14016.149;15273 B14016.150;13990 B14016.151;14901 B14016.246;14922 B14016.153;15273 B14016.154;15435 B14016.155;15528 B14016.156;15541 B14016.157;15717 B14016.158"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03308 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-63815) 16777216, degreeTerms% "03308 1;03319 -1;06826 -1;13149 -1;08149 -1;14545 -1;10753 -2;14901 -2;11625 -2;15273 -2;14071 -1;15528 -1;14410 -1;15717 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03319 B14016.2;06826 B14016.159;08149 B14016.160;10753 B14016.247;11625 B14016.162;10753 B14016.248;11625 B14016.164;14071 B14016.165;14410 B14016.166;13149 B14016.144;14545 B14016.146;14901 B14016.245;15273 B14016.150;14901 B14016.246;15273 B14016.154;15528 B14016.156;15717 B14016.158"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03308 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-76569) 33554432, degreeTerms% "03308 1;03315 -1;06845 -1;13212 -1;08149 -1;14545 -1;10774 -2;14922 -2;11625 -2;15273 -2;14084 -1;15541 -1;14410 -1;15717 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03315 B14016.2;06845 B14016.167;08149 B14016.160;10774 B14016.168;11625 B14016.162;10774 B14016.169;11625 B14016.164;14084 B14016.170;14410 B14016.166;13212 B14016.145;14545 B14016.146;14922 B14016.149;15273 B14016.150;14922 B14016.153;15273 B14016.154;15541 B14016.157;15717 B14016.158"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03308 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-219009) 67108864, degreeTerms% "03308 1;03311 -1;09043 -1;13990 -1;10753 -1;14901 -1;10774 -1;14922 -1;11625 -1;15273 -1;13402 -1;15435 -1;14071 -1;15528 -1;14084 -1;15541 -1;14410 -1;15717 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03311 B14016.171;09043 B14016.172;10753 B14016.247;10774 B14016.168;11625 B14016.162;13402 B14016.173;14071 B14016.165;14084 B14016.170;14410 B14016.166;13990 B14016.147;14901 B14016.245;14922 B14016.149;15273 B14016.150;15435 B14016.155;15528 B14016.156;15541 B14016.157;15717 B14016.158"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-219009) 67108864, degreeTerms% "03308 1;03311 -1;09043 -1;13990 -1;10753 -1;14901 -1;10774 -1;14922 -1;11625 -1;15273 -1;13402 -1;15435 -1;14071 -1;15528 -1;14084 -1;15541 -1;14410 -1;15717 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12036 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3491) 8388608, degreeTerms% "12036 1;12041 -1;21575 -1;23284 -1;23292 -1;30943 -1;23336 -2;31022 -2;31033 -2;37928 -2;31158 -1;38031 -1;38038 -1;43683 -1;43759 -1;43878 -1;43886 -1;44160 -1;43938 -2;44193 -2;44203 -2;44270 -2;44327 -1;44444 -1;44450 -1;44556 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12041 B14016.174;21575 B14016.175;23284 B14016.176;23292 B14016.177;30943 B14016.178;23336 B14016.179;31022 B14016.180;31033 B14016.181;37928 B14016.182;23336 B14016.183;31022 B14016.184;31033 B14016.185;37928 B14016.186;31158 B14016.187;38031 B14016.188;38038 B14016.189;43683 B14016.190;43759 B14016.191;43878 B14016.192;43886 B14016.193;44160 B14016.194;43938 B14016.195;44193 B14016.196;44203 B14016.197;44270 B14016.198;43938 B14016.199;44193 B14016.200;44203 B14016.201;44270 B14016.202;44327 B14016.203;44444 B14016.204;44450 B14016.205;44556 B14016.206"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12036 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-509913) 67108864, degreeTerms% "12036 1;12040 -1;21990 -1;23284 -1;25334 -1;30943 -1;28202 -2;31022 -2;35165 -2;37928 -2;37877 -1;38031 -1;43661 -1;43683 -1;32420 -1;43878 -1;35476 -1;44160 -1;40914 -2;44193 -2;41494 -2;44270 -2;44372 -1;44444 -1;44501 -1;44556 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12040 B14016.174;21990 B14016.207;23284 B14016.176;25334 B14016.208;30943 B14016.178;28202 B14016.209;31022 B14016.180;35165 B14016.210;37928 B14016.182;28202 B14016.211;31022 B14016.184;35165 B14016.212;37928 B14016.186;37877 B14016.213;38031 B14016.188;43661 B14016.214;43683 B14016.190;32420 B14016.215;43878 B14016.192;35476 B14016.216;44160 B14016.194;40914 B14016.249;44193 B14016.196;41494 B14016.218;44270 B14016.198;40914 B14016.250;44193 B14016.200;41494 B14016.220;44270 B14016.202;44372 B14016.221;44444 B14016.204;44501 B14016.222;44556 B14016.206"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12036 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-113181) 16777216, degreeTerms% "12036 1;12039 -1;22000 -1;23292 -1;25334 -1;30943 -1;28217 -2;31033 -2;35165 -2;37928 -2;37885 -1;38038 -1;43661 -1;43683 -1;32425 -1;43886 -1;35476 -1;44160 -1;40917 -2;44203 -2;41494 -2;44270 -2;44378 -1;44450 -1;44501 -1;44556 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12039 B14016.174;22000 B14016.223;23292 B14016.177;25334 B14016.208;30943 B14016.178;28217 B14016.224;31033 B14016.181;35165 B14016.210;37928 B14016.182;28217 B14016.225;31033 B14016.185;35165 B14016.212;37928 B14016.186;37885 B14016.226;38038 B14016.189;43661 B14016.214;43683 B14016.190;32425 B14016.227;43886 B14016.193;35476 B14016.216;44160 B14016.194;40917 B14016.228;44203 B14016.197;41494 B14016.218;44270 B14016.198;40917 B14016.229;44203 B14016.201;41494 B14016.220;44270 B14016.202;44378 B14016.230;44450 B14016.205;44501 B14016.222;44556 B14016.206"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12036 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-120527) 67108864, degreeTerms% "12036 1;12038 -1;22602 -1;23336 -1;28202 -1;31022 -1;28217 -1;31033 -1;35165 -1;37928 -1;30755 -1;31158 -1;37877 -1;38031 -1;37885 -1;38038 -1;43661 -1;43683 -1;38387 -1;43938 -1;40914 -1;44193 -1;40917 -1;44203 -1;41494 -1;44270 -1;44302 -1;44327 -1;44372 -1;44444 -1;44378 -1;44450 -1;44501 -1;44556 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12038 B14016.231;22602 B14016.232;23336 B14016.179;28202 B14016.209;31022 B14016.180;28217 B14016.224;31033 B14016.181;35165 B14016.210;37928 B14016.182;30755 B14016.233;31158 B14016.187;37877 B14016.213;38031 B14016.188;37885 B14016.226;38038 B14016.189;43661 B14016.214;43683 B14016.190;38387 B14016.234;43938 B14016.195;40914 B14016.249;44193 B14016.196;40917 B14016.228;44203 B14016.197;41494 B14016.218;44270 B14016.198;44302 B14016.235;44327 B14016.203;44372 B14016.221;44444 B14016.204;44378 B14016.230;44450 B14016.205;44501 B14016.222;44556 B14016.206"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-120527) 67108864, degreeTerms% "12036 1;12038 -1;22602 -1;23336 -1;28202 -1;31022 -1;28217 -1;31033 -1;35165 -1;37928 -1;30755 -1;31158 -1;37877 -1;38031 -1;37885 -1;38038 -1;43661 -1;43683 -1;38387 -1;43938 -1;40914 -1;44193 -1;40917 -1;44203 -1;41494 -1;44270 -1;44302 -1;44327 -1;44372 -1;44444 -1;44378 -1;44450 -1;44501 -1;44556 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows14112
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14128

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12036 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-152509) 67108864, degreeTerms% "12036 1;12037 -1;30878 -1;43759 -1;32420 -1;43878 -1;32425 -1;43886 -1;35476 -1;44160 -1;38387 -2;43938 -2;40914 -2;44193 -2;40917 -2;44203 -2;41494 -2;44270 -2;44302 -1;44327 -1;44372 -1;44444 -1;44378 -1;44450 -1;44501 -1;44556 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12037 B14016.174;30878 B14016.236;43759 B14016.191;32420 B14016.215;43878 B14016.192;32425 B14016.227;43886 B14016.193;35476 B14016.216;44160 B14016.194;38387 B14016.234;43938 B14016.195;40914 B14016.249;44193 B14016.196;40917 B14016.228;44203 B14016.197;41494 B14016.218;44270 B14016.198;38387 B14016.237;43938 B14016.199;40914 B14016.250;44193 B14016.200;40917 B14016.229;44203 B14016.201;41494 B14016.220;44270 B14016.202;44302 B14016.235;44327 B14016.203;44372 B14016.221;44444 B14016.204;44378 B14016.230;44450 B14016.205;44501 B14016.222;44556 B14016.206"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03373 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-284331) 16777216, degreeTerms% "03373 1;03374 -1;12048 -1;13156 -1;13336 -1;14560 -1;13858 -1;14895 -1;15052 -1;15302 -1;13997 -1;14970 -1;15078 -1;15367 -1;15465 -1;15577 -1;15646 -1;15750 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03374 B14016.2;12048 B14016.143;13156 B14016.144;13336 B14016.145;14560 B14016.251;13858 B14016.147;14895 B14016.148;15052 B14016.149;15302 B14016.150;13997 B14016.151;14970 B14016.152;15078 B14016.153;15367 B14016.252;15465 B14016.155;15577 B14016.156;15646 B14016.157;15750 B14016.158"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03373 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-322397) 67108864, degreeTerms% "03373 1;03388 -1;06870 -1;13156 -1;08170 -1;14560 -1;10747 -1;14895 -1;11650 -1;15302 -1;10801 -1;14970 -1;11694 -1;15367 -1;14123 -1;15577 -1;14432 -1;15750 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03388 B14016.2;06870 B14016.159;08170 B14016.160;10747 B14016.161;11650 B14016.162;10801 B14016.163;11694 B14016.164;14123 B14016.165;14432 B14016.166;13156 B14016.144;14560 B14016.251;14895 B14016.148;15302 B14016.150;14970 B14016.152;15367 B14016.252;15577 B14016.156;15750 B14016.158"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03373 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-404323) 33554432, degreeTerms% "03373 1;03383 -1;06981 -1;13336 -1;08170 -1;14560 -1;10885 -1;15052 -1;11650 -1;15302 -1;10899 -1;15078 -1;11694 -1;15367 -1;14255 -1;15646 -1;14432 -1;15750 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03383 B14016.2;06981 B14016.167;08170 B14016.160;10885 B14016.168;11650 B14016.162;10899 B14016.169;11694 B14016.164;14255 B14016.170;14432 B14016.166;13336 B14016.145;14560 B14016.251;15052 B14016.149;15302 B14016.150;15078 B14016.153;15367 B14016.252;15646 B14016.157;15750 B14016.158"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03373 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1217575) 67108864, degreeTerms% "03373 1;03379 -1;08951 -1;13858 -1;10747 -1;14895 -1;10885 -1;15052 -1;11650 -1;15302 -1;13427 -1;15465 -1;14123 -1;15577 -1;14255 -1;15646 -1;14432 -1;15750 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03379 B14016.2;08951 B14016.172;10747 B14016.161;10885 B14016.168;11650 B14016.162;13427 B14016.173;14123 B14016.165;14255 B14016.170;14432 B14016.166;13858 B14016.147;14895 B14016.148;15052 B14016.149;15302 B14016.150;15465 B14016.155;15577 B14016.156;15646 B14016.157;15750 B14016.158"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03373 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-731059) 67108864, degreeTerms% "03373 1;03376 -1;09057 -1;13997 -1;10801 -1;14970 -1;10899 -1;15078 -1;11694 -1;15367 -1;13427 -1;15465 -1;14123 -1;15577 -1;14255 -1;15646 -1;14432 -1;15750 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03376 B14016.2;09057 B14016.253;10801 B14016.163;10899 B14016.169;11694 B14016.164;13427 B14016.173;14123 B14016.165;14255 B14016.170;14432 B14016.166;13997 B14016.151;14970 B14016.152;15078 B14016.153;15367 B14016.252;15465 B14016.155;15577 B14016.156;15646 B14016.157;15750 B14016.158"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12042 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-795901) 33554432, degreeTerms% "12042 1;12048 -1;21576 -1;23285 -1;23295 -1;30944 -1;23332 -1;31021 -1;31036 -1;37929 -1;23337 -1;31023 -1;31039 -1;37931 -1;31155 -1;38030 -1;38041 -1;43684 -1;43760 -1;43879 -1;43888 -1;44161 -1;43935 -1;44192 -1;44205 -1;44271 -1;43939 -1;44194 -1;44207 -1;44272 -1;44325 -1;44445 -1;44452 -1;44557 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12048 B14016.174;21576 B14016.175;23285 B14016.176;23295 B14016.177;30944 B14016.178;23332 B14016.179;31021 B14016.180;31036 B14016.181;37929 B14016.182;23337 B14016.183;31023 B14016.184;31039 B14016.185;37931 B14016.186;31155 B14016.187;38030 B14016.188;38041 B14016.189;43684 B14016.190;43760 B14016.191;43879 B14016.192;43888 B14016.193;44161 B14016.194;43935 B14016.195;44192 B14016.196;44205 B14016.197;44271 B14016.198;43939 B14016.199;44194 B14016.200;44207 B14016.201;44272 B14016.202;44325 B14016.203;44445 B14016.204;44452 B14016.205;44557 B14016.206"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12042 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (51731) 67108864, degreeTerms% "12042 1;12047 -1;21991 -1;23285 -1;25340 -1;30944 -1;28191 -1;31021 -1;35170 -1;37929 -1;28203 -1;31023 -1;35178 -1;37931 -1;37876 -1;38030 -1;43662 -1;43684 -1;32429 -1;43879 -1;35481 -1;44161 -1;40913 -1;44192 -1;41502 -1;44271 -1;40925 -1;44194 -1;41523 -1;44272 -1;44373 -1;44445 -1;44502 -1;44557 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12047 B14016.174;21991 B14016.207;23285 B14016.176;25340 B14016.208;30944 B14016.178;28191 B14016.209;31021 B14016.180;35170 B14016.210;37929 B14016.182;28203 B14016.211;31023 B14016.184;35178 B14016.212;37931 B14016.186;37876 B14016.213;38030 B14016.188;43662 B14016.214;43684 B14016.190;32429 B14016.215;43879 B14016.192;35481 B14016.216;44161 B14016.194;40913 B14016.217;44192 B14016.196;41502 B14016.218;44271 B14016.198;40925 B14016.219;44194 B14016.200;41523 B14016.220;44272 B14016.202;44373 B14016.221;44445 B14016.204;44502 B14016.222;44557 B14016.206"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12042 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-164939) 16777216, degreeTerms% "12042 1;12046 -1;22019 -1;23295 -1;25340 -1;30944 -1;28238 -1;31036 -1;35170 -1;37929 -1;28252 -1;31039 -1;35178 -1;37931 -1;37888 -1;38041 -1;43662 -1;43684 -1;32461 -1;43888 -1;35481 -1;44161 -1;40939 -1;44205 -1;41502 -1;44271 -1;40943 -1;44207 -1;41523 -1;44272 -1;44380 -1;44452 -1;44502 -1;44557 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12046 B14016.174;22019 B14016.223;23295 B14016.177;25340 B14016.208;30944 B14016.178;28238 B14016.224;31036 B14016.181;35170 B14016.210;37929 B14016.182;28252 B14016.225;31039 B14016.185;35178 B14016.212;37931 B14016.186;37888 B14016.226;38041 B14016.189;43662 B14016.214;43684 B14016.190;32461 B14016.227;43888 B14016.193;35481 B14016.216;44161 B14016.194;40939 B14016.228;44205 B14016.197;41502 B14016.218;44271 B14016.198;40943 B14016.229;44207 B14016.201;41523 B14016.220;44272 B14016.202;44380 B14016.230;44452 B14016.205;44502 B14016.222;44557 B14016.206"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12042 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (233461) 67108864, degreeTerms% "12042 1;12045 -1;22582 -1;23332 -1;28191 -1;31021 -1;28238 -1;31036 -1;35170 -1;37929 -1;30752 -1;31155 -1;37876 -1;38030 -1;37888 -1;38041 -1;43662 -1;43684 -1;38360 -1;43935 -1;40913 -1;44192 -1;40939 -1;44205 -1;41502 -1;44271 -1;44300 -1;44325 -1;44373 -1;44445 -1;44380 -1;44452 -1;44502 -1;44557 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12045 B14016.174;22582 B14016.232;23332 B14016.179;28191 B14016.209;31021 B14016.180;28238 B14016.224;31036 B14016.181;35170 B14016.210;37929 B14016.182;30752 B14016.233;31155 B14016.187;37876 B14016.213;38030 B14016.188;37888 B14016.226;38041 B14016.189;43662 B14016.214;43684 B14016.190;38360 B14016.234;43935 B14016.195;40913 B14016.217;44192 B14016.196;40939 B14016.228;44205 B14016.197;41502 B14016.218;44271 B14016.198;44300 B14016.235;44325 B14016.203;44373 B14016.221;44445 B14016.204;44380 B14016.230;44452 B14016.205;44502 B14016.222;44557 B14016.206"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12042 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-772355) 33554432, degreeTerms% "12042 1;12044 -1;22603 -1;23337 -1;28203 -1;31023 -1;28252 -1;31039 -1;35178 -1;37931 -1;30752 -1;31155 -1;37876 -1;38030 -1;37888 -1;38041 -1;43662 -1;43684 -1;38390 -1;43939 -1;40925 -1;44194 -1;40943 -1;44207 -1;41523 -1;44272 -1;44300 -1;44325 -1;44373 -1;44445 -1;44380 -1;44452 -1;44502 -1;44557 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12044 B14016.174;22603 B14016.254;23337 B14016.183;28203 B14016.211;31023 B14016.184;28252 B14016.225;31039 B14016.185;35178 B14016.212;37931 B14016.186;30752 B14016.233;31155 B14016.187;37876 B14016.213;38030 B14016.188;37888 B14016.226;38041 B14016.189;43662 B14016.214;43684 B14016.190;38390 B14016.237;43939 B14016.199;40925 B14016.219;44194 B14016.200;40943 B14016.229;44207 B14016.201;41523 B14016.220;44272 B14016.202;44300 B14016.235;44325 B14016.203;44373 B14016.221;44445 B14016.204;44380 B14016.230;44452 B14016.205;44502 B14016.222;44557 B14016.206"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12042 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-9873) 16777216, degreeTerms% "12042 1;12043 -1;30882 -1;43760 -1;32429 -1;43879 -1;32461 -1;43888 -1;35481 -1;44161 -1;38360 -1;43935 -1;40913 -1;44192 -1;40939 -1;44205 -1;41502 -1;44271 -1;38390 -1;43939 -1;40925 -1;44194 -1;40943 -1;44207 -1;41523 -1;44272 -1;44300 -1;44325 -1;44373 -1;44445 -1;44380 -1;44452 -1;44502 -1;44557 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12043 B14016.174;30882 B14016.236;43760 B14016.191;32429 B14016.215;43879 B14016.192;32461 B14016.227;43888 B14016.193;35481 B14016.216;44161 B14016.194;38360 B14016.234;43935 B14016.195;40913 B14016.217;44192 B14016.196;40939 B14016.228;44205 B14016.197;41502 B14016.218;44271 B14016.198;38390 B14016.237;43939 B14016.199;40925 B14016.219;44194 B14016.200;40943 B14016.229;44207 B14016.201;41523 B14016.220;44272 B14016.202;44300 B14016.235;44325 B14016.203;44373 B14016.221;44445 B14016.204;44380 B14016.230;44452 B14016.205;44502 B14016.222;44557 B14016.206"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03423 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1675413) 33554432, degreeTerms% "03423 1;03424 -1;12055 -1;13181 -1;13258 -1;14575 -1;13865 -1;14977 -1;14937 -1;15326 -1;14004 -1;15005 -1;15028 -1;15378 -1;15475 -1;15615 -1;15597 -1;15767 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03424 B14016.2;12055 B14016.255;13258 B14016.144;13181 B14016.145;14575 B14016.251;13865 B14016.147;14937 B14016.148;14977 B14016.238;15326 B14016.150;14004 B14016.256;15028 B14016.246;15005 B14016.239;15378 B14016.252;15475 B14016.155;15597 B14016.156;15615 B14016.157;15767 B14016.158"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03423 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1482539) 16777216, degreeTerms% "03423 1;03433 -1;06924 -1;13181 -1;08186 -1;14575 -1;10839 -1;14977 -1;11668 -1;15326 -1;10860 -1;15005 -1;11712 -1;15378 -1;14216 -1;15615 -1;14448 -1;15767 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03433 B14016.2;06924 B14016.167;08186 B14016.160;10839 B14016.241;11668 B14016.162;10860 B14016.257;11712 B14016.164;14216 B14016.170;14448 B14016.166;13181 B14016.145;14575 B14016.251;14977 B14016.238;15326 B14016.150;15005 B14016.239;15378 B14016.252;15615 B14016.157;15767 B14016.158"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03423 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-334485) 67108864, degreeTerms% "03423 1;03438 -1;06898 -1;13258 -1;08186 -1;14575 -1;10789 -1;14937 -1;11668 -1;15326 -1;10819 -1;15028 -1;11712 -1;15378 -1;14144 -1;15597 -1;14448 -1;15767 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03438 B14016.2;06898 B14016.159;08186 B14016.160;10789 B14016.161;11668 B14016.162;10819 B14016.248;11712 B14016.164;14144 B14016.165;14448 B14016.166;13258 B14016.144;14575 B14016.251;14937 B14016.148;15326 B14016.150;15028 B14016.246;15378 B14016.252;15597 B14016.156;15767 B14016.158"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03423 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-460577) 16777216, degreeTerms% "03423 1;03429 -1;08965 -1;13865 -1;10839 -1;14977 -1;10789 -1;14937 -1;11668 -1;15326 -1;13437 -1;15475 -1;14216 -1;15615 -1;14144 -1;15597 -1;14448 -1;15767 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03429 B14016.2;08965 B14016.172;10789 B14016.161;10839 B14016.241;11668 B14016.162;13437 B14016.173;14144 B14016.165;14216 B14016.170;14448 B14016.166;13865 B14016.147;14937 B14016.148;14977 B14016.238;15326 B14016.150;15475 B14016.155;15597 B14016.156;15615 B14016.157;15767 B14016.158"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14128
end
end

/- ENReplay.Batches.Degree.B0221 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows14144

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03423 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3460195) 67108864, degreeTerms% "03423 1;03426 -1;09070 -1;14004 -1;10860 -1;15005 -1;10819 -1;15028 -1;11712 -1;15378 -1;13437 -1;15475 -1;14216 -1;15615 -1;14144 -1;15597 -1;14448 -1;15767 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03426 B14016.2;09070 B14016.253;10819 B14016.248;10860 B14016.257;11712 B14016.164;13437 B14016.173;14144 B14016.165;14216 B14016.170;14448 B14016.166;14004 B14016.256;15028 B14016.246;15005 B14016.239;15378 B14016.252;15475 B14016.155;15597 B14016.156;15615 B14016.157;15767 B14016.158"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12049 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-149905) 8388608, degreeTerms% "12049 1;12055 -1;21577 -1;23287 -1;23293 -1;30946 -1;23333 -1;31025 -1;31032 -1;37932 -1;23338 -1;31028 -1;31034 -1;37934 -1;31156 -1;38033 -1;38037 -1;43686 -1;43761 -1;43880 -1;43887 -1;44162 -1;43936 -1;44195 -1;44202 -1;44273 -1;43940 -1;44197 -1;44204 -1;44274 -1;44326 -1;44446 -1;44451 -1;44558 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12055 B14016.174;21577 B14016.175;23287 B14016.176;23293 B14016.177;30946 B14016.178;23333 B14016.179;31025 B14016.180;31032 B14016.181;37932 B14016.182;23338 B14016.183;31028 B14016.184;31034 B14016.185;37934 B14016.186;31156 B14016.187;38033 B14016.188;38037 B14016.189;43686 B14016.190;43761 B14016.191;43880 B14016.192;43887 B14016.193;44162 B14016.194;43936 B14016.195;44195 B14016.196;44202 B14016.197;44273 B14016.198;43940 B14016.199;44197 B14016.200;44204 B14016.201;44274 B14016.202;44326 B14016.203;44446 B14016.204;44451 B14016.205;44558 B14016.206"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12049 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-588357) 8388608, degreeTerms% "12049 1;12054 -1;21995 -1;23287 -1;25343 -1;30946 -1;28205 -1;31025 -1;35173 -1;37932 -1;28210 -1;31028 -1;35180 -1;37934 -1;37880 -1;38033 -1;43663 -1;43686 -1;32441 -1;43880 -1;35484 -1;44162 -1;40926 -1;44195 -1;41506 -1;44273 -1;40930 -1;44197 -1;41525 -1;44274 -1;44374 -1;44446 -1;44503 -1;44558 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12054 B14016.174;21995 B14016.207;23287 B14016.176;25343 B14016.208;30946 B14016.178;28205 B14016.209;31025 B14016.180;35173 B14016.258;37932 B14016.182;28210 B14016.211;31028 B14016.184;35180 B14016.212;37934 B14016.186;37880 B14016.213;38033 B14016.188;43663 B14016.214;43686 B14016.190;32441 B14016.215;43880 B14016.192;35484 B14016.259;44162 B14016.194;40926 B14016.217;44195 B14016.196;41506 B14016.260;44273 B14016.198;40930 B14016.219;44197 B14016.200;41525 B14016.220;44274 B14016.202;44374 B14016.221;44446 B14016.204;44503 B14016.222;44558 B14016.206"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12049 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1105329) 16777216, degreeTerms% "12049 1;12053 -1;22007 -1;23293 -1;25343 -1;30946 -1;28198 -1;31032 -1;35173 -1;37932 -1;28225 -1;31034 -1;35180 -1;37934 -1;37884 -1;38037 -1;43663 -1;43686 -1;32435 -1;43887 -1;35484 -1;44162 -1;40919 -1;44202 -1;41506 -1;44273 -1;40935 -1;44204 -1;41525 -1;44274 -1;44379 -1;44451 -1;44503 -1;44558 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12053 B14016.174;22007 B14016.223;23293 B14016.177;25343 B14016.208;30946 B14016.178;28198 B14016.224;31032 B14016.181;35173 B14016.258;37932 B14016.182;28225 B14016.225;31034 B14016.185;35180 B14016.212;37934 B14016.186;37884 B14016.226;38037 B14016.189;43663 B14016.214;43686 B14016.190;32435 B14016.227;43887 B14016.193;35484 B14016.259;44162 B14016.194;40919 B14016.243;44202 B14016.197;41506 B14016.260;44273 B14016.198;40935 B14016.229;44204 B14016.201;41525 B14016.220;44274 B14016.202;44379 B14016.230;44451 B14016.205;44503 B14016.222;44558 B14016.206"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12049 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2426899) 67108864, degreeTerms% "12049 1;12052 -1;22583 -1;23333 -1;28205 -1;31025 -1;28198 -1;31032 -1;35173 -1;37932 -1;30753 -1;31156 -1;37880 -1;38033 -1;37884 -1;38037 -1;43663 -1;43686 -1;38362 -1;43936 -1;40926 -1;44195 -1;40919 -1;44202 -1;41506 -1;44273 -1;44301 -1;44326 -1;44374 -1;44446 -1;44379 -1;44451 -1;44503 -1;44558 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12052 B14016.174;22583 B14016.261;23333 B14016.179;28205 B14016.209;31025 B14016.180;28198 B14016.224;31032 B14016.181;35173 B14016.258;37932 B14016.182;30753 B14016.233;31156 B14016.187;37880 B14016.213;38033 B14016.188;37884 B14016.226;38037 B14016.189;43663 B14016.214;43686 B14016.190;38362 B14016.262;43936 B14016.195;40926 B14016.217;44195 B14016.196;40919 B14016.243;44202 B14016.197;41506 B14016.260;44273 B14016.198;44301 B14016.235;44326 B14016.203;44374 B14016.221;44446 B14016.204;44379 B14016.230;44451 B14016.205;44503 B14016.222;44558 B14016.206"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12049 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1327271) 33554432, degreeTerms% "12049 1;12051 -1;22604 -1;23338 -1;28210 -1;31028 -1;28225 -1;31034 -1;35180 -1;37934 -1;30753 -1;31156 -1;37880 -1;38033 -1;37884 -1;38037 -1;43663 -1;43686 -1;38392 -1;43940 -1;40930 -1;44197 -1;40935 -1;44204 -1;41525 -1;44274 -1;44301 -1;44326 -1;44374 -1;44446 -1;44379 -1;44451 -1;44503 -1;44558 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12051 B14016.174;22604 B14016.254;23338 B14016.183;28210 B14016.211;31028 B14016.184;28225 B14016.225;31034 B14016.185;35180 B14016.212;37934 B14016.186;30753 B14016.233;31156 B14016.187;37880 B14016.213;38033 B14016.188;37884 B14016.226;38037 B14016.189;43663 B14016.214;43686 B14016.190;38392 B14016.237;43940 B14016.199;40930 B14016.219;44197 B14016.200;40935 B14016.229;44204 B14016.201;41525 B14016.220;44274 B14016.202;44301 B14016.235;44326 B14016.203;44374 B14016.221;44446 B14016.204;44379 B14016.230;44451 B14016.205;44503 B14016.222;44558 B14016.206"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12049 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1998505) 16777216, degreeTerms% "12049 1;12050 -1;30885 -1;43761 -1;32441 -1;43880 -1;32435 -1;43887 -1;35484 -1;44162 -1;38362 -1;43936 -1;40926 -1;44195 -1;40919 -1;44202 -1;41506 -1;44273 -1;38392 -1;43940 -1;40930 -1;44197 -1;40935 -1;44204 -1;41525 -1;44274 -1;44301 -1;44326 -1;44374 -1;44446 -1;44379 -1;44451 -1;44503 -1;44558 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12050 B14016.174;30885 B14016.263;43761 B14016.191;32441 B14016.215;43880 B14016.192;32435 B14016.227;43887 B14016.193;35484 B14016.259;44162 B14016.194;38362 B14016.262;43936 B14016.195;40926 B14016.217;44195 B14016.196;40919 B14016.243;44202 B14016.197;41506 B14016.260;44273 B14016.198;38392 B14016.237;43940 B14016.199;40930 B14016.219;44197 B14016.200;40935 B14016.229;44204 B14016.201;41525 B14016.220;44274 B14016.202;44301 B14016.235;44326 B14016.203;44374 B14016.221;44446 B14016.204;44379 B14016.230;44451 B14016.205;44503 B14016.222;44558 B14016.206"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03493 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2645633) 67108864, degreeTerms% "03493 1;03494 -1;12061 -1;13187 -1;13342 -1;14590 -1;13912 -2;14991 -2;15090 -2;15390 -2;15444 -1;15628 -1;15689 -1;15790 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03494 B14016.2;12061 B14016.143;13187 B14016.144;13342 B14016.145;14590 B14016.146;13912 B14016.147;14991 B14016.148;15090 B14016.149;15390 B14016.150;13912 B14016.151;14991 B14016.152;15090 B14016.153;15390 B14016.154;15444 B14016.264;15628 B14016.156;15689 B14016.157;15790 B14016.158"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03493 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3843857) 67108864, degreeTerms% "03493 1;03504 -1;06937 -1;13187 -1;08219 -1;14590 -1;10846 -2;14991 -2;11744 -2;15390 -2;14229 -1;15628 -1;14476 -1;15790 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03504 B14016.2;06937 B14016.159;08219 B14016.160;10846 B14016.161;11744 B14016.162;10846 B14016.163;11744 B14016.164;14229 B14016.165;14476 B14016.166;13187 B14016.144;14590 B14016.146;14991 B14016.148;15390 B14016.150;14991 B14016.152;15390 B14016.154;15628 B14016.156;15790 B14016.158"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03493 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-48501) 4194304, degreeTerms% "03493 1;03500 -1;07001 -1;13342 -1;08219 -1;14590 -1;10912 -2;15090 -2;11744 -2;15390 -2;14289 -1;15689 -1;14476 -1;15790 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03500 B14016.2;07001 B14016.167;08219 B14016.160;10912 B14016.241;11744 B14016.162;10912 B14016.257;11744 B14016.164;14289 B14016.170;14476 B14016.166;13342 B14016.145;14590 B14016.146;15090 B14016.149;15390 B14016.150;15090 B14016.153;15390 B14016.154;15689 B14016.157;15790 B14016.158"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03493 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-966705) 67108864, degreeTerms% "03493 1;03496 -1;08997 -1;13912 -1;10846 -1;14991 -1;10912 -1;15090 -1;11744 -1;15390 -1;13412 -1;15444 -1;14229 -1;15628 -1;14289 -1;15689 -1;14476 -1;15790 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03496 B14016.171;08997 B14016.172;10846 B14016.161;10912 B14016.241;11744 B14016.162;13412 B14016.265;14229 B14016.165;14289 B14016.170;14476 B14016.166;13912 B14016.147;14991 B14016.148;15090 B14016.149;15390 B14016.150;15444 B14016.264;15628 B14016.156;15689 B14016.157;15790 B14016.158"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-966705) 67108864, degreeTerms% "03493 1;03496 -1;08997 -1;13912 -1;10846 -1;14991 -1;10912 -1;15090 -1;11744 -1;15390 -1;13412 -1;15444 -1;14229 -1;15628 -1;14289 -1;15689 -1;14476 -1;15790 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12056 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-300187) 67108864, degreeTerms% "12056 1;12061 -1;21578 -1;23288 -1;23296 -1;30948 -1;23334 -2;31026 -2;31037 -2;37936 -2;31154 -1;38032 -1;38040 -1;43687 -1;43762 -1;43881 -1;43889 -1;44163 -1;43937 -2;44196 -2;44206 -2;44275 -2;44324 -1;44447 -1;44453 -1;44559 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12061 B14016.174;21578 B14016.175;23288 B14016.176;23296 B14016.177;30948 B14016.178;23334 B14016.179;31026 B14016.180;31037 B14016.181;37936 B14016.182;23334 B14016.183;31026 B14016.184;31037 B14016.185;37936 B14016.186;31154 B14016.187;38032 B14016.188;38040 B14016.189;43687 B14016.190;43762 B14016.191;43881 B14016.192;43889 B14016.193;44163 B14016.194;43937 B14016.195;44196 B14016.196;44206 B14016.197;44275 B14016.198;43937 B14016.199;44196 B14016.200;44206 B14016.201;44275 B14016.202;44324 B14016.203;44447 B14016.204;44453 B14016.205;44559 B14016.206"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12056 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-216533) 16777216, degreeTerms% "12056 1;12060 -1;21996 -1;23288 -1;25346 -1;30948 -1;28206 -2;31026 -2;35181 -2;37936 -2;37879 -1;38032 -1;43664 -1;43687 -1;32443 -1;43881 -1;35493 -1;44163 -1;40928 -2;44196 -2;41527 -2;44275 -2;44375 -1;44447 -1;44504 -1;44559 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12060 B14016.174;21996 B14016.207;23288 B14016.176;25346 B14016.208;30948 B14016.178;28206 B14016.209;31026 B14016.180;35181 B14016.210;37936 B14016.182;28206 B14016.211;31026 B14016.184;35181 B14016.212;37936 B14016.186;37879 B14016.213;38032 B14016.188;43664 B14016.214;43687 B14016.190;32443 B14016.215;43881 B14016.192;35493 B14016.216;44163 B14016.194;40928 B14016.217;44196 B14016.196;41527 B14016.218;44275 B14016.198;40928 B14016.219;44196 B14016.200;41527 B14016.220;44275 B14016.202;44375 B14016.221;44447 B14016.204;44504 B14016.222;44559 B14016.206"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12056 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-602681) 33554432, degreeTerms% "12056 1;12059 -1;22020 -1;23296 -1;25346 -1;30948 -1;28243 -2;31037 -2;35181 -2;37936 -2;37887 -1;38040 -1;43664 -1;43687 -1;32464 -1;43889 -1;35493 -1;44163 -1;40945 -2;44206 -2;41527 -2;44275 -2;44381 -1;44453 -1;44504 -1;44559 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12059 B14016.174;22020 B14016.223;23296 B14016.177;25346 B14016.208;30948 B14016.178;28243 B14016.224;31037 B14016.181;35181 B14016.210;37936 B14016.182;28243 B14016.225;31037 B14016.185;35181 B14016.212;37936 B14016.186;37887 B14016.226;38040 B14016.189;43664 B14016.214;43687 B14016.190;32464 B14016.227;43889 B14016.193;35493 B14016.216;44163 B14016.194;40945 B14016.228;44206 B14016.197;41527 B14016.218;44275 B14016.198;40945 B14016.229;44206 B14016.201;41527 B14016.220;44275 B14016.202;44381 B14016.230;44453 B14016.205;44504 B14016.222;44559 B14016.206"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12056 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-237145) 33554432, degreeTerms% "12056 1;12058 -1;22590 -1;23334 -1;28206 -1;31026 -1;28243 -1;31037 -1;35181 -1;37936 -1;30751 -1;31154 -1;37879 -1;38032 -1;37887 -1;38040 -1;43664 -1;43687 -1;38369 -1;43937 -1;40928 -1;44196 -1;40945 -1;44206 -1;41527 -1;44275 -1;44299 -1;44324 -1;44375 -1;44447 -1;44381 -1;44453 -1;44504 -1;44559 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12058 B14016.231;22590 B14016.232;23334 B14016.179;28206 B14016.209;31026 B14016.180;28243 B14016.224;31037 B14016.181;35181 B14016.210;37936 B14016.182;30751 B14016.233;31154 B14016.187;37879 B14016.213;38032 B14016.188;37887 B14016.226;38040 B14016.189;43664 B14016.214;43687 B14016.190;38369 B14016.234;43937 B14016.195;40928 B14016.217;44196 B14016.196;40945 B14016.228;44206 B14016.197;41527 B14016.218;44275 B14016.198;44299 B14016.235;44324 B14016.203;44375 B14016.221;44447 B14016.204;44381 B14016.230;44453 B14016.205;44504 B14016.222;44559 B14016.206"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14144
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14160

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12056 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-237145) 33554432, degreeTerms% "12056 1;12058 -1;22590 -1;23334 -1;28206 -1;31026 -1;28243 -1;31037 -1;35181 -1;37936 -1;30751 -1;31154 -1;37879 -1;38032 -1;37887 -1;38040 -1;43664 -1;43687 -1;38369 -1;43937 -1;40928 -1;44196 -1;40945 -1;44206 -1;41527 -1;44275 -1;44299 -1;44324 -1;44375 -1;44447 -1;44381 -1;44453 -1;44504 -1;44559 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12058 B14016.231;22590 B14016.232;23334 B14016.179;28206 B14016.209;31026 B14016.180;28243 B14016.224;31037 B14016.181;35181 B14016.210;37936 B14016.182;30751 B14016.233;31154 B14016.187;37879 B14016.213;38032 B14016.188;37887 B14016.226;38040 B14016.189;43664 B14016.214;43687 B14016.190;38369 B14016.234;43937 B14016.195;40928 B14016.217;44196 B14016.196;40945 B14016.228;44206 B14016.197;41527 B14016.218;44275 B14016.198;44299 B14016.235;44324 B14016.203;44375 B14016.221;44447 B14016.204;44381 B14016.230;44453 B14016.205;44504 B14016.222;44559 B14016.206"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12056 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1692017) 67108864, degreeTerms% "12056 1;12057 -1;30889 -1;43762 -1;32443 -1;43881 -1;32464 -1;43889 -1;35493 -1;44163 -1;38369 -2;43937 -2;40928 -2;44196 -2;40945 -2;44206 -2;41527 -2;44275 -2;44299 -1;44324 -1;44375 -1;44447 -1;44381 -1;44453 -1;44504 -1;44559 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12057 B14016.174;30889 B14016.236;43762 B14016.191;32443 B14016.215;43881 B14016.192;32464 B14016.227;43889 B14016.193;35493 B14016.216;44163 B14016.194;38369 B14016.234;43937 B14016.195;40928 B14016.217;44196 B14016.196;40945 B14016.228;44206 B14016.197;41527 B14016.218;44275 B14016.198;38369 B14016.237;43937 B14016.199;40928 B14016.219;44196 B14016.200;40945 B14016.229;44206 B14016.201;41527 B14016.220;44275 B14016.202;44299 B14016.235;44324 B14016.203;44375 B14016.221;44447 B14016.204;44381 B14016.230;44453 B14016.205;44504 B14016.222;44559 B14016.206"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12062 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (118183) 16777216, degreeTerms% "12062 1;12066 -1;21579 -1;23304 -2;30955 -1;23346 -2;31050 -4;37945 -2;31165 -1;38043 -2;43688 -1;43749 -1;43890 -2;44164 -1;43941 -2;44208 -4;44276 -2;44328 -1;44454 -2;44560 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12066 B14016.174;21579 B14016.175;23304 B14016.176;23304 B14016.177;30955 B14016.178;23346 B14016.179;31050 B14016.180;31050 B14016.181;37945 B14016.182;23346 B14016.183;31050 B14016.184;31050 B14016.185;37945 B14016.186;31165 B14016.187;38043 B14016.188;38043 B14016.189;43688 B14016.190;43749 B14016.191;43890 B14016.192;43890 B14016.193;44164 B14016.194;43941 B14016.195;44208 B14016.196;44208 B14016.197;44276 B14016.198;43941 B14016.199;44208 B14016.200;44208 B14016.201;44276 B14016.202;44328 B14016.203;44454 B14016.204;44454 B14016.205;44560 B14016.206"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12062 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (370931) 67108864, degreeTerms% "12062 1;12065 -1;22021 -1;23304 -1;25359 -1;30955 -1;28253 -2;31050 -2;35193 -2;37945 -2;37890 -1;38043 -1;43665 -1;43688 -1;32450 -1;43890 -1;35494 -1;44164 -1;40952 -2;44208 -2;41545 -2;44276 -2;44382 -1;44454 -1;44505 -1;44560 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12065 B14016.242;22021 B14016.207;23304 B14016.176;25359 B14016.208;30955 B14016.178;28253 B14016.209;31050 B14016.180;35193 B14016.210;37945 B14016.182;28253 B14016.211;31050 B14016.184;35193 B14016.212;37945 B14016.186;37890 B14016.213;38043 B14016.188;43665 B14016.214;43688 B14016.190;32450 B14016.215;43890 B14016.192;35494 B14016.216;44164 B14016.194;40952 B14016.217;44208 B14016.196;41545 B14016.218;44276 B14016.198;40952 B14016.219;44208 B14016.200;41545 B14016.220;44276 B14016.202;44382 B14016.221;44454 B14016.204;44505 B14016.222;44560 B14016.206"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (370931) 67108864, degreeTerms% "12062 1;12065 -1;22021 -1;23304 -1;25359 -1;30955 -1;28253 -2;31050 -2;35193 -2;37945 -2;37890 -1;38043 -1;43665 -1;43688 -1;32450 -1;43890 -1;35494 -1;44164 -1;40952 -2;44208 -2;41545 -2;44276 -2;44382 -1;44454 -1;44505 -1;44560 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12062 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-471461) 67108864, degreeTerms% "12062 1;12064 -1;22605 -1;23346 -1;28253 -2;31050 -2;35193 -1;37945 -1;30756 -1;31165 -1;37890 -2;38043 -2;43665 -1;43688 -1;38377 -1;43941 -1;40952 -2;44208 -2;41545 -1;44276 -1;44303 -1;44328 -1;44382 -2;44454 -2;44505 -1;44560 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12064 B14016.231;22605 B14016.232;23346 B14016.179;28253 B14016.209;31050 B14016.180;28253 B14016.224;31050 B14016.181;35193 B14016.210;37945 B14016.182;30756 B14016.233;31165 B14016.187;37890 B14016.213;38043 B14016.188;37890 B14016.226;38043 B14016.189;43665 B14016.214;43688 B14016.190;38377 B14016.234;43941 B14016.195;40952 B14016.217;44208 B14016.196;40952 B14016.243;44208 B14016.197;41545 B14016.218;44276 B14016.198;44303 B14016.235;44328 B14016.203;44382 B14016.221;44454 B14016.204;44382 B14016.230;44454 B14016.205;44505 B14016.222;44560 B14016.206"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-471461) 67108864, degreeTerms% "12062 1;12064 -1;22605 -1;23346 -1;28253 -2;31050 -2;35193 -1;37945 -1;30756 -1;31165 -1;37890 -2;38043 -2;43665 -1;43688 -1;38377 -1;43941 -1;40952 -2;44208 -2;41545 -1;44276 -1;44303 -1;44328 -1;44382 -2;44454 -2;44505 -1;44560 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12062 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1605867) 67108864, degreeTerms% "12062 1;12063 -1;30865 -1;43749 -1;32450 -2;43890 -2;35494 -1;44164 -1;38377 -2;43941 -2;40952 -4;44208 -4;41545 -2;44276 -2;44303 -1;44328 -1;44382 -2;44454 -2;44505 -1;44560 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12063 B14016.174;30865 B14016.236;43749 B14016.191;32450 B14016.215;43890 B14016.192;32450 B14016.227;43890 B14016.193;35494 B14016.216;44164 B14016.194;38377 B14016.234;43941 B14016.195;40952 B14016.217;44208 B14016.196;40952 B14016.243;44208 B14016.197;41545 B14016.218;44276 B14016.198;38377 B14016.237;43941 B14016.199;40952 B14016.219;44208 B14016.200;40952 B14016.244;44208 B14016.201;41545 B14016.220;44276 B14016.202;44303 B14016.235;44328 B14016.203;44382 B14016.221;44454 B14016.204;44382 B14016.230;44454 B14016.205;44505 B14016.222;44560 B14016.206"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12067 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-511985) 67108864, degreeTerms% "12067 1;12071 -1;21581 -1;23305 -2;30956 -1;23350 -2;31052 -4;37946 -2;31169 -1;38045 -2;43689 -1;43753 -1;43893 -2;44166 -1;43946 -2;44211 -4;44277 -2;44332 -1;44455 -2;44561 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12071 B14016.174;21581 B14016.175;23305 B14016.176;23305 B14016.177;30956 B14016.178;23350 B14016.179;31052 B14016.180;31052 B14016.181;37946 B14016.182;23350 B14016.183;31052 B14016.184;31052 B14016.185;37946 B14016.186;31169 B14016.187;38045 B14016.188;38045 B14016.189;43689 B14016.190;43753 B14016.191;43893 B14016.192;43893 B14016.193;44166 B14016.194;43946 B14016.195;44211 B14016.196;44211 B14016.197;44277 B14016.198;43946 B14016.199;44211 B14016.200;44211 B14016.201;44277 B14016.202;44332 B14016.203;44455 B14016.204;44455 B14016.205;44561 B14016.206"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12067 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-192683) 33554432, degreeTerms% "12067 1;12070 -1;22001 -1;23305 -1;25337 -1;30956 -1;28218 -2;31052 -2;35168 -2;37946 -2;37892 -1;38045 -1;43666 -1;43689 -1;32422 -1;43893 -1;35477 -1;44166 -1;40922 -2;44211 -2;41499 -2;44277 -2;44383 -1;44455 -1;44506 -1;44561 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12070 B14016.242;22001 B14016.207;23305 B14016.176;25337 B14016.208;30956 B14016.178;28218 B14016.209;31052 B14016.180;35168 B14016.210;37946 B14016.182;28218 B14016.211;31052 B14016.184;35168 B14016.212;37946 B14016.186;37892 B14016.213;38045 B14016.188;43666 B14016.214;43689 B14016.190;32422 B14016.215;43893 B14016.192;35477 B14016.216;44166 B14016.194;40922 B14016.249;44211 B14016.196;41499 B14016.218;44277 B14016.198;40922 B14016.250;44211 B14016.200;41499 B14016.220;44277 B14016.202;44383 B14016.221;44455 B14016.204;44506 B14016.222;44561 B14016.206"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-192683) 33554432, degreeTerms% "12067 1;12070 -1;22001 -1;23305 -1;25337 -1;30956 -1;28218 -2;31052 -2;35168 -2;37946 -2;37892 -1;38045 -1;43666 -1;43689 -1;32422 -1;43893 -1;35477 -1;44166 -1;40922 -2;44211 -2;41499 -2;44277 -2;44383 -1;44455 -1;44506 -1;44561 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12067 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-228637) 33554432, degreeTerms% "12067 1;12069 -1;22606 -1;23350 -1;28218 -2;31052 -2;35168 -1;37946 -1;30760 -1;31169 -1;37892 -2;38045 -2;43666 -1;43689 -1;38379 -1;43946 -1;40922 -2;44211 -2;41499 -1;44277 -1;44307 -1;44332 -1;44383 -2;44455 -2;44506 -1;44561 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12069 B14016.231;22606 B14016.232;23350 B14016.179;28218 B14016.209;31052 B14016.180;28218 B14016.224;31052 B14016.181;35168 B14016.210;37946 B14016.182;30760 B14016.233;31169 B14016.187;37892 B14016.213;38045 B14016.188;37892 B14016.226;38045 B14016.189;43666 B14016.214;43689 B14016.190;38379 B14016.234;43946 B14016.195;40922 B14016.249;44211 B14016.196;40922 B14016.228;44211 B14016.197;41499 B14016.218;44277 B14016.198;44307 B14016.235;44332 B14016.203;44383 B14016.221;44455 B14016.204;44383 B14016.230;44455 B14016.205;44506 B14016.222;44561 B14016.206"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-228637) 33554432, degreeTerms% "12067 1;12069 -1;22606 -1;23350 -1;28218 -2;31052 -2;35168 -1;37946 -1;30760 -1;31169 -1;37892 -2;38045 -2;43666 -1;43689 -1;38379 -1;43946 -1;40922 -2;44211 -2;41499 -1;44277 -1;44307 -1;44332 -1;44383 -2;44455 -2;44506 -1;44561 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12067 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-76209) 16777216, degreeTerms% "12067 1;12068 -1;30867 -1;43753 -1;32422 -2;43893 -2;35477 -1;44166 -1;38379 -2;43946 -2;40922 -4;44211 -4;41499 -2;44277 -2;44307 -1;44332 -1;44383 -2;44455 -2;44506 -1;44561 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12068 B14016.174;30867 B14016.236;43753 B14016.191;32422 B14016.215;43893 B14016.192;32422 B14016.227;43893 B14016.193;35477 B14016.216;44166 B14016.194;38379 B14016.234;43946 B14016.195;40922 B14016.249;44211 B14016.196;40922 B14016.228;44211 B14016.197;41499 B14016.218;44277 B14016.198;38379 B14016.237;43946 B14016.199;40922 B14016.250;44211 B14016.200;40922 B14016.229;44211 B14016.201;41499 B14016.220;44277 B14016.202;44307 B14016.235;44332 B14016.203;44383 B14016.221;44455 B14016.204;44383 B14016.230;44455 B14016.205;44506 B14016.222;44561 B14016.206"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12072 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-334625) 33554432, degreeTerms% "12072 1;12078 -1;21582 -1;23306 -1;23308 -1;30957 -1;23347 -1;31051 -1;31055 -1;37947 -1;23351 -1;31053 -1;31058 -1;37949 -1;31167 -1;38044 -1;38047 -1;43690 -1;43754 -1;43894 -1;43895 -1;44167 -1;43944 -1;44210 -1;44213 -1;44278 -1;43947 -1;44212 -1;44215 -1;44279 -1;44331 -1;44456 -1;44457 -1;44562 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12078 B14016.174;21582 B14016.175;23306 B14016.176;23308 B14016.177;30957 B14016.178;23347 B14016.179;31051 B14016.180;31055 B14016.181;37947 B14016.182;23351 B14016.183;31053 B14016.184;31058 B14016.185;37949 B14016.186;31167 B14016.187;38044 B14016.188;38047 B14016.189;43690 B14016.190;43754 B14016.191;43894 B14016.192;43895 B14016.193;44167 B14016.194;43944 B14016.195;44210 B14016.196;44213 B14016.197;44278 B14016.198;43947 B14016.199;44212 B14016.200;44215 B14016.201;44279 B14016.202;44331 B14016.203;44456 B14016.204;44457 B14016.205;44562 B14016.206"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12072 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-448087) 16777216, degreeTerms% "12072 1;12077 -1;22008 -1;23306 -1;25353 -1;30957 -1;28199 -1;31051 -1;35176 -1;37947 -1;28226 -1;31053 -1;35189 -1;37949 -1;37891 -1;38044 -1;43667 -1;43690 -1;32431 -1;43894 -1;35485 -1;44167 -1;40921 -1;44210 -1;41511 -1;44278 -1;40937 -1;44212 -1;41535 -1;44279 -1;44384 -1;44456 -1;44507 -1;44562 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12077 B14016.174;22008 B14016.207;23306 B14016.176;25353 B14016.208;30957 B14016.178;28199 B14016.209;31051 B14016.180;35176 B14016.210;37947 B14016.182;28226 B14016.211;31053 B14016.184;35189 B14016.212;37949 B14016.186;37891 B14016.213;38044 B14016.188;43667 B14016.214;43690 B14016.190;32431 B14016.215;43894 B14016.192;35485 B14016.216;44167 B14016.194;40921 B14016.217;44210 B14016.196;41511 B14016.218;44278 B14016.198;40937 B14016.219;44212 B14016.200;41535 B14016.220;44279 B14016.202;44384 B14016.221;44456 B14016.204;44507 B14016.222;44562 B14016.206"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14160
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14176

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12072 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-401631) 33554432, degreeTerms% "12072 1;12076 -1;22022 -1;23308 -1;25353 -1;30957 -1;28239 -1;31055 -1;35176 -1;37947 -1;28254 -1;31058 -1;35189 -1;37949 -1;37895 -1;38047 -1;43667 -1;43690 -1;32452 -1;43895 -1;35485 -1;44167 -1;40941 -1;44213 -1;41511 -1;44278 -1;40951 -1;44215 -1;41535 -1;44279 -1;44385 -1;44457 -1;44507 -1;44562 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12076 B14016.174;22022 B14016.223;23308 B14016.177;25353 B14016.208;30957 B14016.178;28239 B14016.224;31055 B14016.181;35176 B14016.210;37947 B14016.182;28254 B14016.225;31058 B14016.185;35189 B14016.212;37949 B14016.186;37895 B14016.226;38047 B14016.189;43667 B14016.214;43690 B14016.190;32452 B14016.227;43895 B14016.193;35485 B14016.216;44167 B14016.194;40941 B14016.243;44213 B14016.197;41511 B14016.218;44278 B14016.198;40951 B14016.229;44215 B14016.201;41535 B14016.220;44279 B14016.202;44385 B14016.230;44457 B14016.205;44507 B14016.222;44562 B14016.206"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12072 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-678969) 67108864, degreeTerms% "12072 1;12075 -1;22584 -1;23347 -1;28199 -1;31051 -1;28239 -1;31055 -1;35176 -1;37947 -1;30758 -1;31167 -1;37891 -1;38044 -1;37895 -1;38047 -1;43667 -1;43690 -1;38357 -1;43944 -1;40921 -1;44210 -1;40941 -1;44213 -1;41511 -1;44278 -1;44306 -1;44331 -1;44384 -1;44456 -1;44385 -1;44457 -1;44507 -1;44562 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12075 B14016.174;22584 B14016.232;23347 B14016.179;28199 B14016.209;31051 B14016.180;28239 B14016.224;31055 B14016.181;35176 B14016.210;37947 B14016.182;30758 B14016.233;31167 B14016.187;37891 B14016.213;38044 B14016.188;37895 B14016.226;38047 B14016.189;43667 B14016.214;43690 B14016.190;38357 B14016.234;43944 B14016.195;40921 B14016.217;44210 B14016.196;40941 B14016.243;44213 B14016.197;41511 B14016.218;44278 B14016.198;44306 B14016.235;44331 B14016.203;44384 B14016.221;44456 B14016.204;44385 B14016.230;44457 B14016.205;44507 B14016.222;44562 B14016.206"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12072 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3316177) 67108864, degreeTerms% "12072 1;12074 -1;22607 -1;23351 -1;28226 -1;31053 -1;28254 -1;31058 -1;35189 -1;37949 -1;30758 -1;31167 -1;37891 -1;38044 -1;37895 -1;38047 -1;43667 -1;43690 -1;38381 -1;43947 -1;40937 -1;44212 -1;40951 -1;44215 -1;41535 -1;44279 -1;44306 -1;44331 -1;44384 -1;44456 -1;44385 -1;44457 -1;44507 -1;44562 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12074 B14016.174;22607 B14016.254;23351 B14016.183;28226 B14016.211;31053 B14016.184;28254 B14016.225;31058 B14016.185;35189 B14016.212;37949 B14016.186;30758 B14016.233;31167 B14016.187;37891 B14016.213;38044 B14016.188;37895 B14016.226;38047 B14016.189;43667 B14016.214;43690 B14016.190;38381 B14016.237;43947 B14016.199;40937 B14016.219;44212 B14016.200;40951 B14016.229;44215 B14016.201;41535 B14016.220;44279 B14016.202;44306 B14016.235;44331 B14016.203;44384 B14016.221;44456 B14016.204;44385 B14016.230;44457 B14016.205;44507 B14016.222;44562 B14016.206"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12072 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-4617011) 33554432, degreeTerms% "12072 1;12073 -1;30868 -1;43754 -1;32431 -1;43894 -1;32452 -1;43895 -1;35485 -1;44167 -1;38357 -1;43944 -1;40921 -1;44210 -1;40941 -1;44213 -1;41511 -1;44278 -1;38381 -1;43947 -1;40937 -1;44212 -1;40951 -1;44215 -1;41535 -1;44279 -1;44306 -1;44331 -1;44384 -1;44456 -1;44385 -1;44457 -1;44507 -1;44562 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12073 B14016.174;30868 B14016.236;43754 B14016.191;32431 B14016.215;43894 B14016.192;32452 B14016.227;43895 B14016.193;35485 B14016.216;44167 B14016.194;38357 B14016.234;43944 B14016.195;40921 B14016.217;44210 B14016.196;40941 B14016.243;44213 B14016.197;41511 B14016.218;44278 B14016.198;38381 B14016.237;43947 B14016.199;40937 B14016.219;44212 B14016.200;40951 B14016.229;44215 B14016.201;41535 B14016.220;44279 B14016.202;44306 B14016.235;44331 B14016.203;44384 B14016.221;44456 B14016.204;44385 B14016.230;44457 B14016.205;44507 B14016.222;44562 B14016.206"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12079 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-738303) 67108864, degreeTerms% "12079 1;12083 -1;21583 -1;23309 -2;30959 -1;23348 -2;31056 -4;37951 -2;31166 -1;38046 -2;43691 -1;43755 -1;43896 -2;44168 -1;43945 -2;44214 -4;44280 -2;44330 -1;44458 -2;44563 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12083 B14016.174;21583 B14016.175;23309 B14016.176;23309 B14016.177;30959 B14016.178;23348 B14016.179;31056 B14016.180;31056 B14016.181;37951 B14016.182;23348 B14016.183;31056 B14016.184;31056 B14016.185;37951 B14016.186;31166 B14016.187;38046 B14016.188;38046 B14016.189;43691 B14016.190;43755 B14016.191;43896 B14016.192;43896 B14016.193;44168 B14016.194;43945 B14016.195;44214 B14016.196;44214 B14016.197;44280 B14016.198;43945 B14016.199;44214 B14016.200;44214 B14016.201;44280 B14016.202;44330 B14016.203;44458 B14016.204;44458 B14016.205;44563 B14016.206"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12079 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-130603) 16777216, degreeTerms% "12079 1;12082 -1;22023 -1;23309 -1;25360 -1;30959 -1;28244 -2;31056 -2;35192 -2;37951 -2;37894 -1;38046 -1;43668 -1;43691 -1;32454 -1;43896 -1;35496 -1;44168 -1;40950 -2;44214 -2;41542 -2;44280 -2;44386 -1;44458 -1;44508 -1;44563 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12082 B14016.242;22023 B14016.207;23309 B14016.176;25360 B14016.208;30959 B14016.178;28244 B14016.209;31056 B14016.180;35192 B14016.210;37951 B14016.182;28244 B14016.211;31056 B14016.184;35192 B14016.212;37951 B14016.186;37894 B14016.213;38046 B14016.188;43668 B14016.214;43691 B14016.190;32454 B14016.215;43896 B14016.192;35496 B14016.216;44168 B14016.194;40950 B14016.217;44214 B14016.196;41542 B14016.218;44280 B14016.198;40950 B14016.219;44214 B14016.200;41542 B14016.220;44280 B14016.202;44386 B14016.221;44458 B14016.204;44508 B14016.222;44563 B14016.206"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-130603) 16777216, degreeTerms% "12079 1;12082 -1;22023 -1;23309 -1;25360 -1;30959 -1;28244 -2;31056 -2;35192 -2;37951 -2;37894 -1;38046 -1;43668 -1;43691 -1;32454 -1;43896 -1;35496 -1;44168 -1;40950 -2;44214 -2;41542 -2;44280 -2;44386 -1;44458 -1;44508 -1;44563 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12079 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-480443) 67108864, degreeTerms% "12079 1;12081 -1;22591 -1;23348 -1;28244 -2;31056 -2;35192 -1;37951 -1;30757 -1;31166 -1;37894 -2;38046 -2;43668 -1;43691 -1;38366 -1;43945 -1;40950 -2;44214 -2;41542 -1;44280 -1;44305 -1;44330 -1;44386 -2;44458 -2;44508 -1;44563 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12081 B14016.231;22591 B14016.232;23348 B14016.179;28244 B14016.209;31056 B14016.180;28244 B14016.224;31056 B14016.181;35192 B14016.210;37951 B14016.182;30757 B14016.233;31166 B14016.187;37894 B14016.213;38046 B14016.188;37894 B14016.226;38046 B14016.189;43668 B14016.214;43691 B14016.190;38366 B14016.234;43945 B14016.195;40950 B14016.217;44214 B14016.196;40950 B14016.243;44214 B14016.197;41542 B14016.218;44280 B14016.198;44305 B14016.235;44330 B14016.203;44386 B14016.221;44458 B14016.204;44386 B14016.230;44458 B14016.205;44508 B14016.222;44563 B14016.206"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-480443) 67108864, degreeTerms% "12079 1;12081 -1;22591 -1;23348 -1;28244 -2;31056 -2;35192 -1;37951 -1;30757 -1;31166 -1;37894 -2;38046 -2;43668 -1;43691 -1;38366 -1;43945 -1;40950 -2;44214 -2;41542 -1;44280 -1;44305 -1;44330 -1;44386 -2;44458 -2;44508 -1;44563 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12079 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-781871) 67108864, degreeTerms% "12079 1;12080 -1;30870 -1;43755 -1;32454 -2;43896 -2;35496 -1;44168 -1;38366 -2;43945 -2;40950 -4;44214 -4;41542 -2;44280 -2;44305 -1;44330 -1;44386 -2;44458 -2;44508 -1;44563 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12080 B14016.174;30870 B14016.236;43755 B14016.191;32454 B14016.215;43896 B14016.192;32454 B14016.227;43896 B14016.193;35496 B14016.216;44168 B14016.194;38366 B14016.234;43945 B14016.195;40950 B14016.217;44214 B14016.196;40950 B14016.243;44214 B14016.197;41542 B14016.218;44280 B14016.198;38366 B14016.237;43945 B14016.199;40950 B14016.219;44214 B14016.200;40950 B14016.244;44214 B14016.201;41542 B14016.220;44280 B14016.202;44305 B14016.235;44330 B14016.203;44386 B14016.221;44458 B14016.204;44386 B14016.230;44458 B14016.205;44508 B14016.222;44563 B14016.206"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03275 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-582229) 67108864, degreeTerms% "03275 1;03276 -1;12088 -1;13193 -2;14540 -1;14029 -2;14882 -4;15261 -2;15423 -1;15510 -2;15700 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03276 B14016.2;12088 B14016.143;13193 B14016.144;13193 B14016.145;14540 B14016.266;14029 B14016.147;14882 B14016.245;14882 B14016.149;15261 B14016.267;14029 B14016.151;14882 B14016.246;14882 B14016.153;15261 B14016.252;15423 B14016.155;15510 B14016.156;15510 B14016.157;15700 B14016.158"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03275 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-212501) 33554432, degreeTerms% "03275 1;03282 -1;06813 -1;13193 -1;08138 -1;14540 -1;10727 -2;14882 -2;11607 -2;15261 -2;14052 -1;15510 -1;14400 -1;15700 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03282 B14016.240;06813 B14016.159;08138 B14016.268;10727 B14016.247;11607 B14016.162;10727 B14016.248;11607 B14016.164;14052 B14016.165;14400 B14016.166;13193 B14016.144;14540 B14016.266;14882 B14016.245;15261 B14016.267;14882 B14016.246;15261 B14016.252;15510 B14016.156;15700 B14016.158"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-212501) 33554432, degreeTerms% "03275 1;03282 -1;06813 -1;13193 -1;08138 -1;14540 -1;10727 -2;14882 -2;11607 -2;15261 -2;14052 -1;15510 -1;14400 -1;15700 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03275 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-39737) 8388608, degreeTerms% "03275 1;03278 -1;09030 -1;14029 -1;10727 -2;14882 -2;11607 -1;15261 -1;13390 -1;15423 -1;14052 -2;15510 -2;14400 -1;15700 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03278 B14016.171;09030 B14016.172;10727 B14016.247;10727 B14016.168;11607 B14016.162;13390 B14016.173;14052 B14016.165;14052 B14016.170;14400 B14016.166;14029 B14016.147;14882 B14016.245;14882 B14016.149;15261 B14016.267;15423 B14016.155;15510 B14016.156;15510 B14016.157;15700 B14016.158"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-39737) 8388608, degreeTerms% "03275 1;03278 -1;09030 -1;14029 -1;10727 -2;14882 -2;11607 -1;15261 -1;13390 -1;15423 -1;14052 -2;15510 -2;14400 -1;15700 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12084 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1512405) 67108864, degreeTerms% "12084 1;12088 -1;21584 -1;23310 -2;30960 -1;23366 -2;31067 -4;37952 -2;31184 -1;38054 -2;43692 -1;43767 -1;43908 -2;44169 -1;43968 -2;44216 -4;44281 -2;44333 -1;44459 -2;44564 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12088 B14016.174;21584 B14016.175;23310 B14016.176;23310 B14016.177;30960 B14016.178;23366 B14016.179;31067 B14016.180;31067 B14016.181;37952 B14016.182;23366 B14016.183;31067 B14016.184;31067 B14016.185;37952 B14016.186;31184 B14016.187;38054 B14016.188;38054 B14016.189;43692 B14016.190;43767 B14016.191;43908 B14016.192;43908 B14016.193;44169 B14016.194;43968 B14016.195;44216 B14016.269;44216 B14016.270;44281 B14016.198;43968 B14016.199;44216 B14016.271;44216 B14016.272;44281 B14016.202;44333 B14016.273;44459 B14016.204;44459 B14016.205;44564 B14016.206"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14176
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14192

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12084 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-16089) 33554432, degreeTerms% "12084 1;12087 -1;21997 -1;23310 -1;25333 -1;30960 -1;28211 -2;31067 -2;35163 -2;37952 -2;37906 -1;38054 -1;43669 -1;43692 -1;32418 -1;43908 -1;35474 -1;44169 -1;40911 -2;44216 -2;41491 -2;44281 -2;44387 -1;44459 -1;44509 -1;44564 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12087 B14016.242;21997 B14016.207;23310 B14016.176;25333 B14016.208;30960 B14016.178;28211 B14016.209;31067 B14016.180;35163 B14016.210;37952 B14016.182;28211 B14016.211;31067 B14016.184;35163 B14016.212;37952 B14016.186;37906 B14016.213;38054 B14016.188;43669 B14016.214;43692 B14016.190;32418 B14016.215;43908 B14016.192;35474 B14016.216;44169 B14016.194;40911 B14016.249;44216 B14016.269;41491 B14016.218;44281 B14016.198;40911 B14016.250;44216 B14016.271;41491 B14016.220;44281 B14016.202;44387 B14016.221;44459 B14016.204;44509 B14016.222;44564 B14016.206"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-16089) 33554432, degreeTerms% "12084 1;12087 -1;21997 -1;23310 -1;25333 -1;30960 -1;28211 -2;31067 -2;35163 -2;37952 -2;37906 -1;38054 -1;43669 -1;43692 -1;32418 -1;43908 -1;35474 -1;44169 -1;40911 -2;44216 -2;41491 -2;44281 -2;44387 -1;44459 -1;44509 -1;44564 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12084 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-30295) 33554432, degreeTerms% "12084 1;12086 -1;22608 -1;23366 -1;28211 -2;31067 -2;35163 -1;37952 -1;30775 -1;31184 -1;37906 -2;38054 -2;43669 -1;43692 -1;38386 -1;43968 -1;40911 -2;44216 -2;41491 -1;44281 -1;44308 -1;44333 -1;44387 -2;44459 -2;44509 -1;44564 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12086 B14016.231;22608 B14016.232;23366 B14016.179;28211 B14016.209;31067 B14016.180;28211 B14016.224;31067 B14016.181;35163 B14016.210;37952 B14016.182;30775 B14016.233;31184 B14016.187;37906 B14016.213;38054 B14016.188;37906 B14016.226;38054 B14016.189;43669 B14016.214;43692 B14016.190;38386 B14016.234;43968 B14016.195;40911 B14016.249;44216 B14016.269;40911 B14016.228;44216 B14016.270;41491 B14016.218;44281 B14016.198;44308 B14016.274;44333 B14016.273;44387 B14016.221;44459 B14016.204;44387 B14016.230;44459 B14016.205;44509 B14016.222;44564 B14016.206"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-30295) 33554432, degreeTerms% "12084 1;12086 -1;22608 -1;23366 -1;28211 -2;31067 -2;35163 -1;37952 -1;30775 -1;31184 -1;37906 -2;38054 -2;43669 -1;43692 -1;38386 -1;43968 -1;40911 -2;44216 -2;41491 -1;44281 -1;44308 -1;44333 -1;44387 -2;44459 -2;44509 -1;44564 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12084 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1563689) 67108864, degreeTerms% "12084 1;12085 -1;30876 -1;43767 -1;32418 -2;43908 -2;35474 -1;44169 -1;38386 -2;43968 -2;40911 -4;44216 -4;41491 -2;44281 -2;44308 -1;44333 -1;44387 -2;44459 -2;44509 -1;44564 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12085 B14016.174;30876 B14016.236;43767 B14016.191;32418 B14016.215;43908 B14016.192;32418 B14016.227;43908 B14016.193;35474 B14016.216;44169 B14016.194;38386 B14016.234;43968 B14016.195;40911 B14016.249;44216 B14016.269;40911 B14016.228;44216 B14016.270;41491 B14016.218;44281 B14016.198;38386 B14016.237;43968 B14016.199;40911 B14016.250;44216 B14016.271;40911 B14016.229;44216 B14016.272;41491 B14016.220;44281 B14016.202;44308 B14016.274;44333 B14016.273;44387 B14016.221;44459 B14016.204;44387 B14016.230;44459 B14016.205;44509 B14016.222;44564 B14016.206"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03287 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-40993) 2097152, degreeTerms% "03287 1;03288 -1;12095 -1;13200 -1;13225 -1;14544 -1;13879 -1;14889 -1;14915 -1;15266 -1;14036 -1;14908 -1;14929 -1;15272 -1;15428 -1;15521 -1;15534 -1;15710 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03288 B14016.2;12095 B14016.143;13200 B14016.144;13225 B14016.145;14544 B14016.275;13879 B14016.147;14889 B14016.245;14915 B14016.149;15266 B14016.150;14036 B14016.151;14908 B14016.246;14929 B14016.153;15272 B14016.252;15428 B14016.155;15521 B14016.156;15534 B14016.157;15710 B14016.158"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03287 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-649507) 67108864, degreeTerms% "03287 1;03302 -1;06819 -1;13200 -1;08142 -1;14544 -1;10734 -1;14889 -1;11612 -1;15266 -1;10739 -1;14908 -1;11618 -1;15272 -1;14058 -1;15521 -1;14404 -1;15710 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03302 B14016.2;06819 B14016.159;08142 B14016.268;10734 B14016.247;11612 B14016.162;10739 B14016.248;11618 B14016.164;14058 B14016.165;14404 B14016.166;13200 B14016.144;14544 B14016.275;14889 B14016.245;15266 B14016.150;14908 B14016.246;15272 B14016.252;15521 B14016.156;15710 B14016.158"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03287 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (117601) 67108864, degreeTerms% "03287 1;03297 -1;06838 -1;13225 -1;08142 -1;14544 -1;10760 -1;14915 -1;11612 -1;15266 -1;10767 -1;14929 -1;11618 -1;15272 -1;14077 -1;15534 -1;14404 -1;15710 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03297 B14016.2;06838 B14016.167;08142 B14016.268;10760 B14016.168;11612 B14016.162;10767 B14016.169;11618 B14016.164;14077 B14016.170;14404 B14016.166;13225 B14016.145;14544 B14016.275;14915 B14016.149;15266 B14016.150;14929 B14016.153;15272 B14016.252;15534 B14016.157;15710 B14016.158"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03287 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-138999) 67108864, degreeTerms% "03287 1;03293 -1;08937 -1;13879 -1;10734 -1;14889 -1;10760 -1;14915 -1;11612 -1;15266 -1;13395 -1;15428 -1;14058 -1;15521 -1;14077 -1;15534 -1;14404 -1;15710 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03293 B14016.2;08937 B14016.172;10734 B14016.247;10760 B14016.168;11612 B14016.162;13395 B14016.173;14058 B14016.165;14077 B14016.170;14404 B14016.166;13879 B14016.147;14889 B14016.245;14915 B14016.149;15266 B14016.150;15428 B14016.155;15521 B14016.156;15534 B14016.157;15710 B14016.158"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03287 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-800273) 67108864, degreeTerms% "03287 1;03290 -1;09036 -1;14036 -1;10739 -1;14908 -1;10767 -1;14929 -1;11618 -1;15272 -1;13395 -1;15428 -1;14058 -1;15521 -1;14077 -1;15534 -1;14404 -1;15710 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03290 B14016.2;09036 B14016.253;10739 B14016.248;10767 B14016.169;11618 B14016.164;13395 B14016.173;14058 B14016.165;14077 B14016.170;14404 B14016.166;14036 B14016.151;14908 B14016.246;14929 B14016.153;15272 B14016.252;15428 B14016.155;15521 B14016.156;15534 B14016.157;15710 B14016.158"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12089 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-137123) 8388608, degreeTerms% "12089 1;12095 -1;21585 -1;23311 -1;23313 -1;30961 -1;23356 -1;31060 -1;31070 -1;37953 -1;23367 -1;31068 -1;31073 -1;37955 -1;31180 -1;38050 -1;38057 -1;43694 -1;43768 -1;43909 -1;43910 -1;44170 -1;43962 -1;44217 -1;44219 -1;44282 -1;43969 -1;44218 -1;44220 -1;44283 -1;44334 -1;44460 -1;44461 -1;44565 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12095 B14016.174;21585 B14016.175;23311 B14016.176;23313 B14016.177;30961 B14016.178;23356 B14016.179;31060 B14016.180;31070 B14016.181;37953 B14016.182;23367 B14016.183;31068 B14016.184;31073 B14016.185;37955 B14016.186;31180 B14016.187;38050 B14016.188;38057 B14016.189;43694 B14016.190;43768 B14016.191;43909 B14016.192;43910 B14016.193;44170 B14016.194;43962 B14016.195;44217 B14016.196;44219 B14016.270;44282 B14016.198;43969 B14016.199;44218 B14016.271;44220 B14016.272;44283 B14016.202;44334 B14016.273;44460 B14016.204;44461 B14016.205;44565 B14016.206"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12089 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (378311) 67108864, degreeTerms% "12089 1;12094 -1;21998 -1;23311 -1;25335 -1;30961 -1;28192 -1;31060 -1;35164 -1;37953 -1;28212 -1;31068 -1;35166 -1;37955 -1;37899 -1;38050 -1;43670 -1;43694 -1;32419 -1;43909 -1;35475 -1;44170 -1;40912 -1;44217 -1;41492 -1;44282 -1;40915 -1;44218 -1;41495 -1;44283 -1;44388 -1;44460 -1;44510 -1;44565 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12094 B14016.174;21998 B14016.207;23311 B14016.176;25335 B14016.208;30961 B14016.178;28192 B14016.209;31060 B14016.180;35164 B14016.210;37953 B14016.182;28212 B14016.211;31068 B14016.184;35166 B14016.212;37955 B14016.186;37899 B14016.213;38050 B14016.188;43670 B14016.214;43694 B14016.190;32419 B14016.215;43909 B14016.192;35475 B14016.216;44170 B14016.194;40912 B14016.249;44217 B14016.196;41492 B14016.218;44282 B14016.198;40915 B14016.250;44218 B14016.271;41495 B14016.220;44283 B14016.202;44388 B14016.221;44460 B14016.204;44510 B14016.222;44565 B14016.206"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12089 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-6611) 1048576, degreeTerms% "12089 1;12093 -1;22002 -1;23313 -1;25335 -1;30961 -1;28214 -1;31070 -1;35164 -1;37953 -1;28219 -1;31073 -1;35166 -1;37955 -1;37909 -1;38057 -1;43670 -1;43694 -1;32424 -1;43910 -1;35475 -1;44170 -1;40916 -1;44219 -1;41492 -1;44282 -1;40918 -1;44220 -1;41495 -1;44283 -1;44389 -1;44461 -1;44510 -1;44565 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12093 B14016.174;22002 B14016.223;23313 B14016.177;25335 B14016.208;30961 B14016.178;28214 B14016.224;31070 B14016.181;35164 B14016.210;37953 B14016.182;28219 B14016.225;31073 B14016.185;35166 B14016.212;37955 B14016.186;37909 B14016.226;38057 B14016.189;43670 B14016.214;43694 B14016.190;32424 B14016.227;43910 B14016.193;35475 B14016.216;44170 B14016.194;40916 B14016.228;44219 B14016.270;41492 B14016.218;44282 B14016.198;40918 B14016.229;44220 B14016.272;41495 B14016.220;44283 B14016.202;44389 B14016.230;44461 B14016.205;44510 B14016.222;44565 B14016.206"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12089 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-4569) 16777216, degreeTerms% "12089 1;12092 -1;22585 -1;23356 -1;28192 -1;31060 -1;28214 -1;31070 -1;35164 -1;37953 -1;30771 -1;31180 -1;37899 -1;38050 -1;37909 -1;38057 -1;43670 -1;43694 -1;38359 -1;43962 -1;40912 -1;44217 -1;40916 -1;44219 -1;41492 -1;44282 -1;44309 -1;44334 -1;44388 -1;44460 -1;44389 -1;44461 -1;44510 -1;44565 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12092 B14016.174;22585 B14016.232;23356 B14016.179;28192 B14016.209;31060 B14016.180;28214 B14016.224;31070 B14016.181;35164 B14016.210;37953 B14016.182;30771 B14016.233;31180 B14016.187;37899 B14016.213;38050 B14016.188;37909 B14016.226;38057 B14016.189;43670 B14016.214;43694 B14016.190;38359 B14016.234;43962 B14016.195;40912 B14016.249;44217 B14016.196;40916 B14016.228;44219 B14016.270;41492 B14016.218;44282 B14016.198;44309 B14016.274;44334 B14016.273;44388 B14016.221;44460 B14016.204;44389 B14016.230;44461 B14016.205;44510 B14016.222;44565 B14016.206"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12089 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-567031) 67108864, degreeTerms% "12089 1;12091 -1;22609 -1;23367 -1;28212 -1;31068 -1;28219 -1;31073 -1;35166 -1;37955 -1;30771 -1;31180 -1;37899 -1;38050 -1;37909 -1;38057 -1;43670 -1;43694 -1;38388 -1;43969 -1;40915 -1;44218 -1;40918 -1;44220 -1;41495 -1;44283 -1;44309 -1;44334 -1;44388 -1;44460 -1;44389 -1;44461 -1;44510 -1;44565 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12091 B14016.174;22609 B14016.254;23367 B14016.183;28212 B14016.211;31068 B14016.184;28219 B14016.225;31073 B14016.185;35166 B14016.212;37955 B14016.186;30771 B14016.233;31180 B14016.187;37899 B14016.213;38050 B14016.188;37909 B14016.226;38057 B14016.189;43670 B14016.214;43694 B14016.190;38388 B14016.237;43969 B14016.199;40915 B14016.250;44218 B14016.271;40918 B14016.229;44220 B14016.272;41495 B14016.220;44283 B14016.202;44309 B14016.274;44334 B14016.273;44388 B14016.221;44460 B14016.204;44389 B14016.230;44461 B14016.205;44510 B14016.222;44565 B14016.206"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12089 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-9105) 262144, degreeTerms% "12089 1;12090 -1;30877 -1;43768 -1;32419 -1;43909 -1;32424 -1;43910 -1;35475 -1;44170 -1;38359 -1;43962 -1;40912 -1;44217 -1;40916 -1;44219 -1;41492 -1;44282 -1;38388 -1;43969 -1;40915 -1;44218 -1;40918 -1;44220 -1;41495 -1;44283 -1;44309 -1;44334 -1;44388 -1;44460 -1;44389 -1;44461 -1;44510 -1;44565 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12090 B14016.174;30877 B14016.236;43768 B14016.191;32419 B14016.215;43909 B14016.192;32424 B14016.227;43910 B14016.193;35475 B14016.216;44170 B14016.194;38359 B14016.234;43962 B14016.195;40912 B14016.249;44217 B14016.196;40916 B14016.228;44219 B14016.270;41492 B14016.218;44282 B14016.198;38388 B14016.237;43969 B14016.199;40915 B14016.250;44218 B14016.271;40918 B14016.229;44220 B14016.272;41495 B14016.220;44283 B14016.202;44309 B14016.274;44334 B14016.273;44388 B14016.221;44460 B14016.204;44389 B14016.230;44461 B14016.205;44510 B14016.222;44565 B14016.206"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14192
end
end
end
