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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14016
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
public import ENReplay.Keys.P005
public import ENReplay.Keys.P007
public import ENReplay.Keys.P008
public import ENReplay.Keys.P010
public import ENReplay.Keys.P012
public import ENReplay.Keys.P014
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P037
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
public import ENReplay.Keys.P071

@[expose] public section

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
  apply DegreeReuse.ordered_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.ordered_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.ordered_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.ordered_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.ordered_sound
  decide +kernel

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
  apply DegreeReuse.ordered_sound
  decide +kernel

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
  apply DegreeReuse.ordered_sound
  decide +kernel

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
  apply DegreeReuse.ordered_sound
  decide +kernel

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
  apply DegreeReuse.ordered_sound
  decide +kernel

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
  apply DegreeReuse.ordered_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.ordered_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.ordered_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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
  apply DegreeReuse.checkMasks_sound
  decide +kernel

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

end EN.Certificate.ReplayDegreeRows.Rows14064
end
