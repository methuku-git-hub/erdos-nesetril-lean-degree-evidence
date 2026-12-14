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
public import EN.Certificate.ReplayCompact.Counts6Part014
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

@[expose] public section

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.ordered_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.ordered_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.ordered_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.ordered_sound
  decide +kernel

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
  apply DegreeReuse.ordered_sound
  decide +kernel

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
  apply DegreeReuse.ordered_sound
  decide +kernel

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
  apply DegreeReuse.ordered_sound
  decide +kernel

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
  apply DegreeReuse.ordered_sound
  decide +kernel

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
  apply DegreeReuse.ordered_sound
  decide +kernel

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
  apply DegreeReuse.ordered_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.ordered_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.ordered_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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

end EN.Certificate.ReplayDegreeRows.Rows13872
end
