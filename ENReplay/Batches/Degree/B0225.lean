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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayCompact.Counts6Part019
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14400
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P018
public import ENReplay.Keys.P022
public import ENReplay.Keys.P026
public import ENReplay.Keys.P028
public import ENReplay.Keys.P037
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P048
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P059
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P067
public import ENReplay.Keys.P069
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887
public import ENReplay.Keys.P008

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows14400

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03666 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1512761) 67108864, degreeTerms% "03666 1;03672 -1;09463 -1;14312 -1;11644 -1;15310 -1;11675 -1;15348 -1;11913 -1;15718 -1;14263 -1;15674 -1;15296 -1;15844 -1;15339 -1;15862 -1;15710 -1;15897 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03672 B14400.0;09463 B14400.1;11644 B14400.2;11675 B14400.3;11913 B14400.4;14263 B14400.5;15296 B14400.6;15339 B14400.7;15710 B14400.8;14312 B14400.9;15310 B14400.10;15348 B14400.11;15718 B14400.12;15674 B14400.13;15844 B14400.14;15862 B14400.15;15897 B14400.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03666 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-168483) 67108864, degreeTerms% "03666 1;03669 -1;12157 -1;14366 -1;14059 -1;15524 -1;14131 -1;15586 -1;15266 -1;15824 -1;14263 -1;15674 -1;15296 -1;15844 -1;15339 -1;15862 -1;15710 -1;15897 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03669 B14400.0;12157 B14400.17;14059 B14400.18;14131 B14400.19;15266 B14400.20;14263 B14400.5;15296 B14400.6;15339 B14400.7;15710 B14400.8;14366 B14400.21;15524 B14400.22;15586 B14400.23;15824 B14400.24;15674 B14400.13;15844 B14400.14;15862 B14400.15;15897 B14400.16"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12210 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-92507) 67108864, degreeTerms% "12210 1;12216 -1;21606 -1;23405 -1;23408 -1;31131 -1;23418 -1;31135 -1;31140 -1;38001 -1;23442 -1;31223 -1;31231 -1;38090 -1;31242 -1;38094 -1;38102 -1;43715 -1;43794 -1;44022 -1;44024 -1;44283 -1;44030 -1;44286 -1;44289 -1;44594 -1;44080 -1;44460 -1;44465 -1;44671 -1;44470 -1;44674 -1;44677 -1;44759 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12216 B14400.25;21606 B14400.26;23405 B14400.27;23408 B14400.28;31131 B14400.29;23418 B14400.30;31135 B14400.31;31140 B14400.32;38001 B14400.33;23442 B14400.34;31223 B14400.35;31231 B14400.36;38090 B14400.37;31242 B14400.38;38094 B14400.39;38102 B14400.40;43715 B14400.41;43794 B14400.42;44022 B14400.43;44024 B14400.44;44283 B14400.45;44030 B14400.46;44286 B14400.47;44289 B14400.48;44594 B14400.49;44080 B14400.50;44460 B14400.51;44465 B14400.52;44671 B14400.53;44470 B14400.54;44674 B14400.55;44677 B14400.56;44759 B14400.57"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12210 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (228225) 33554432, degreeTerms% "12210 1;12215 -1;22622 -1;23405 -1;28960 -1;31131 -1;28977 -1;31135 -1;35866 -1;38001 -1;30804 -1;31223 -1;37953 -1;38090 -1;37959 -1;38094 -1;43694 -1;43715 -1;38613 -1;44022 -1;41495 -1;44283 -1;41503 -1;44286 -1;42898 -1;44594 -1;44388 -1;44460 -1;44627 -1;44671 -1;44630 -1;44674 -1;44713 -1;44759 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12215 B14400.25;22622 B14400.58;23405 B14400.27;28960 B14400.59;31131 B14400.29;28977 B14400.60;31135 B14400.31;35866 B14400.61;38001 B14400.33;30804 B14400.62;31223 B14400.35;37953 B14400.63;38090 B14400.37;37959 B14400.64;38094 B14400.39;43694 B14400.65;43715 B14400.41;38613 B14400.66;44022 B14400.43;41495 B14400.67;44283 B14400.45;41503 B14400.68;44286 B14400.47;42898 B14400.69;44594 B14400.49;44388 B14400.70;44460 B14400.51;44627 B14400.71;44671 B14400.53;44630 B14400.72;44674 B14400.55;44713 B14400.73;44759 B14400.57"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12210 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (369509) 67108864, degreeTerms% "12210 1;12214 -1;22628 -1;23408 -1;28960 -1;31131 -1;28984 -1;31140 -1;35866 -1;38001 -1;30812 -1;31231 -1;37953 -1;38090 -1;37970 -1;38102 -1;43694 -1;43715 -1;38619 -1;44024 -1;41495 -1;44283 -1;41509 -1;44289 -1;42898 -1;44594 -1;44393 -1;44465 -1;44627 -1;44671 -1;44633 -1;44677 -1;44713 -1;44759 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12214 B14400.25;22628 B14400.74;23408 B14400.28;28960 B14400.59;31131 B14400.29;28984 B14400.75;31140 B14400.32;35866 B14400.61;38001 B14400.33;30812 B14400.76;31231 B14400.36;37953 B14400.63;38090 B14400.37;37970 B14400.77;38102 B14400.40;43694 B14400.65;43715 B14400.41;38619 B14400.78;44024 B14400.44;41495 B14400.67;44283 B14400.45;41509 B14400.79;44289 B14400.48;42898 B14400.69;44594 B14400.49;44393 B14400.80;44465 B14400.52;44627 B14400.71;44671 B14400.53;44633 B14400.81;44677 B14400.56;44713 B14400.73;44759 B14400.57"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12210 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-624193) 67108864, degreeTerms% "12210 1;12213 -1;22651 -1;23418 -1;28977 -1;31135 -1;28984 -1;31140 -1;35866 -1;38001 -1;30823 -1;31242 -1;37959 -1;38094 -1;37970 -1;38102 -1;43694 -1;43715 -1;38654 -1;44030 -1;41503 -1;44286 -1;41509 -1;44289 -1;42898 -1;44594 -1;44398 -1;44470 -1;44630 -1;44674 -1;44633 -1;44677 -1;44713 -1;44759 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12213 B14400.25;22651 B14400.82;23418 B14400.30;28977 B14400.60;31135 B14400.31;28984 B14400.75;31140 B14400.32;35866 B14400.61;38001 B14400.33;30823 B14400.83;31242 B14400.38;37959 B14400.64;38094 B14400.39;37970 B14400.77;38102 B14400.40;43694 B14400.65;43715 B14400.41;38654 B14400.84;44030 B14400.46;41503 B14400.68;44286 B14400.47;41509 B14400.79;44289 B14400.48;42898 B14400.69;44594 B14400.49;44398 B14400.85;44470 B14400.54;44630 B14400.72;44674 B14400.55;44633 B14400.81;44677 B14400.56;44713 B14400.73;44759 B14400.57"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12210 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (194259) 33554432, degreeTerms% "12210 1;12212 -1;23175 -1;23442 -1;30804 -1;31223 -1;30812 -1;31231 -1;37953 -1;38090 -1;30823 -1;31242 -1;37959 -1;38094 -1;37970 -1;38102 -1;43694 -1;43715 -1;44040 -1;44080 -1;44388 -1;44460 -1;44393 -1;44465 -1;44627 -1;44671 -1;44398 -1;44470 -1;44630 -1;44674 -1;44633 -1;44677 -1;44713 -1;44759 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12212 B14400.25;23175 B14400.86;23442 B14400.34;30804 B14400.62;31223 B14400.35;30812 B14400.76;31231 B14400.36;37953 B14400.63;38090 B14400.37;30823 B14400.83;31242 B14400.38;37959 B14400.64;38094 B14400.39;37970 B14400.77;38102 B14400.40;43694 B14400.65;43715 B14400.41;44040 B14400.87;44080 B14400.50;44388 B14400.70;44460 B14400.51;44393 B14400.80;44465 B14400.52;44627 B14400.71;44671 B14400.53;44398 B14400.85;44470 B14400.54;44630 B14400.72;44674 B14400.55;44633 B14400.81;44677 B14400.56;44713 B14400.73;44759 B14400.57"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12210 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-620163) 67108864, degreeTerms% "12210 1;12211 -1;37864 -1;43794 -1;38613 -1;44022 -1;38619 -1;44024 -1;41495 -1;44283 -1;38654 -1;44030 -1;41503 -1;44286 -1;41509 -1;44289 -1;42898 -1;44594 -1;44040 -1;44080 -1;44388 -1;44460 -1;44393 -1;44465 -1;44627 -1;44671 -1;44398 -1;44470 -1;44630 -1;44674 -1;44633 -1;44677 -1;44713 -1;44759 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12211 B14400.25;37864 B14400.88;43794 B14400.42;38613 B14400.66;44022 B14400.43;38619 B14400.78;44024 B14400.44;41495 B14400.67;44283 B14400.45;38654 B14400.84;44030 B14400.46;41503 B14400.68;44286 B14400.47;41509 B14400.79;44289 B14400.48;42898 B14400.69;44594 B14400.49;44040 B14400.87;44080 B14400.50;44388 B14400.70;44460 B14400.51;44393 B14400.80;44465 B14400.52;44627 B14400.71;44671 B14400.53;44398 B14400.85;44470 B14400.54;44630 B14400.72;44674 B14400.55;44633 B14400.81;44677 B14400.56;44713 B14400.73;44759 B14400.57"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03687 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-838929) 33554432, degreeTerms% "03687 1;03688 -1;12222 -1;14169 -2;15285 -1;14200 -1;15334 -2;15730 -1;14372 -1;15593 -2;15829 -1;15562 -1;15858 -2;15906 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03688 B14400.0;12222 B14400.89;14169 B14400.90;14169 B14400.91;15285 B14400.92;14200 B14400.9;15334 B14400.10;15334 B14400.11;15730 B14400.12;14372 B14400.93;15593 B14400.22;15593 B14400.23;15829 B14400.94;15562 B14400.13;15858 B14400.14;15858 B14400.15;15906 B14400.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03687 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (127543) 33554432, degreeTerms% "03687 1;03697 -1;09397 -1;14169 -1;11632 -1;15285 -1;11662 -1;15334 -1;11919 -1;15730 -1;14138 -1;15593 -1;15279 -1;15829 -1;15321 -1;15858 -1;15723 -1;15906 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03697 B14400.95;09397 B14400.96;11632 B14400.97;11662 B14400.2;11919 B14400.4;14138 B14400.18;15279 B14400.98;15321 B14400.6;15723 B14400.8;14169 B14400.90;15285 B14400.92;15334 B14400.10;15730 B14400.12;15593 B14400.22;15829 B14400.94;15858 B14400.14;15906 B14400.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (127543) 33554432, degreeTerms% "03687 1;03697 -1;09397 -1;14169 -1;11632 -1;15285 -1;11662 -1;15334 -1;11919 -1;15730 -1;14138 -1;15593 -1;15279 -1;15829 -1;15321 -1;15858 -1;15723 -1;15906 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03687 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-195467) 33554432, degreeTerms% "03687 1;03693 -1;09421 -1;14200 -1;11662 -2;15334 -2;11919 -1;15730 -1;14091 -1;15562 -1;15321 -2;15858 -2;15723 -1;15906 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03693 B14400.0;09421 B14400.1;11662 B14400.2;11662 B14400.3;11919 B14400.4;14091 B14400.5;15321 B14400.6;15321 B14400.7;15723 B14400.8;14200 B14400.9;15334 B14400.10;15334 B14400.11;15730 B14400.12;15562 B14400.13;15858 B14400.14;15858 B14400.15;15906 B14400.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03687 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-403853) 67108864, degreeTerms% "03687 1;03690 -1;12170 -1;14372 -1;14138 -2;15593 -2;15279 -1;15829 -1;14091 -1;15562 -1;15321 -2;15858 -2;15723 -1;15906 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03690 B14400.0;12170 B14400.99;14138 B14400.18;14138 B14400.19;15279 B14400.98;14091 B14400.5;15321 B14400.6;15321 B14400.7;15723 B14400.8;14372 B14400.93;15593 B14400.22;15593 B14400.23;15829 B14400.94;15562 B14400.13;15858 B14400.14;15858 B14400.15;15906 B14400.16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12217 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (42235) 67108864, degreeTerms% "12217 1;12222 -1;21607 -1;23409 -2;31133 -1;23412 -1;31138 -2;38003 -1;23443 -1;31232 -2;38092 -1;31227 -1;38096 -2;43717 -1;43795 -1;44025 -2;44284 -1;44027 -1;44288 -2;44595 -1;44081 -1;44466 -2;44672 -1;44462 -1;44676 -2;44760 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12222 B14400.25;21607 B14400.26;23409 B14400.27;23409 B14400.28;31133 B14400.29;23412 B14400.30;31138 B14400.31;31138 B14400.32;38003 B14400.33;23443 B14400.100;31232 B14400.35;31232 B14400.36;38092 B14400.37;31227 B14400.38;38096 B14400.101;38096 B14400.102;43717 B14400.41;43795 B14400.42;44025 B14400.43;44025 B14400.44;44284 B14400.45;44027 B14400.46;44288 B14400.47;44288 B14400.48;44595 B14400.49;44081 B14400.103;44466 B14400.51;44466 B14400.52;44672 B14400.53;44462 B14400.54;44676 B14400.104;44676 B14400.105;44760 B14400.57"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12217 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (45351) 33554432, degreeTerms% "12217 1;12221 -1;22629 -1;23409 -1;28964 -1;31133 -1;28980 -1;31138 -1;35868 -1;38003 -1;30813 -1;31232 -1;37956 -1;38092 -1;37962 -1;38096 -1;43695 -1;43717 -1;38621 -1;44025 -1;41497 -1;44284 -1;41507 -1;44288 -1;42900 -1;44595 -1;44394 -1;44466 -1;44628 -1;44672 -1;44632 -1;44676 -1;44714 -1;44760 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12221 B14400.106;22629 B14400.58;23409 B14400.27;28964 B14400.59;31133 B14400.29;28980 B14400.60;31138 B14400.31;35868 B14400.61;38003 B14400.33;30813 B14400.62;31232 B14400.35;37956 B14400.63;38092 B14400.37;37962 B14400.107;38096 B14400.101;43695 B14400.65;43717 B14400.41;38621 B14400.66;44025 B14400.43;41497 B14400.67;44284 B14400.45;41507 B14400.68;44288 B14400.47;42900 B14400.69;44595 B14400.49;44394 B14400.70;44466 B14400.51;44628 B14400.71;44672 B14400.53;44632 B14400.108;44676 B14400.104;44714 B14400.73;44760 B14400.57"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (45351) 33554432, degreeTerms% "12217 1;12221 -1;22629 -1;23409 -1;28964 -1;31133 -1;28980 -1;31138 -1;35868 -1;38003 -1;30813 -1;31232 -1;37956 -1;38092 -1;37962 -1;38096 -1;43695 -1;43717 -1;38621 -1;44025 -1;41497 -1;44284 -1;41507 -1;44288 -1;42900 -1;44595 -1;44394 -1;44466 -1;44628 -1;44672 -1;44632 -1;44676 -1;44714 -1;44760 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows14400
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14416

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12217 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (856987) 67108864, degreeTerms% "12217 1;12220 -1;22634 -1;23412 -1;28980 -2;31138 -2;35868 -1;38003 -1;30808 -1;31227 -1;37962 -2;38096 -2;43695 -1;43717 -1;38634 -1;44027 -1;41507 -2;44288 -2;42900 -1;44595 -1;44390 -1;44462 -1;44632 -2;44676 -2;44714 -1;44760 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12220 B14400.25;22634 B14400.82;23412 B14400.30;28980 B14400.60;31138 B14400.31;28980 B14400.75;31138 B14400.32;35868 B14400.61;38003 B14400.33;30808 B14400.83;31227 B14400.38;37962 B14400.107;38096 B14400.101;37962 B14400.109;38096 B14400.102;43695 B14400.65;43717 B14400.41;38634 B14400.84;44027 B14400.46;41507 B14400.68;44288 B14400.47;41507 B14400.79;44288 B14400.48;42900 B14400.69;44595 B14400.49;44390 B14400.85;44462 B14400.54;44632 B14400.108;44676 B14400.104;44632 B14400.110;44676 B14400.105;44714 B14400.73;44760 B14400.57"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12217 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (70081) 8388608, degreeTerms% "12217 1;12219 -1;23176 -1;23443 -1;30813 -2;31232 -2;37956 -1;38092 -1;30808 -1;31227 -1;37962 -2;38096 -2;43695 -1;43717 -1;44041 -1;44081 -1;44394 -2;44466 -2;44628 -1;44672 -1;44390 -1;44462 -1;44632 -2;44676 -2;44714 -1;44760 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12219 B14400.25;23176 B14400.111;23443 B14400.100;30813 B14400.62;31232 B14400.35;30813 B14400.76;31232 B14400.36;37956 B14400.63;38092 B14400.37;30808 B14400.83;31227 B14400.38;37962 B14400.107;38096 B14400.101;37962 B14400.109;38096 B14400.102;43695 B14400.65;43717 B14400.41;44041 B14400.112;44081 B14400.103;44394 B14400.70;44466 B14400.51;44394 B14400.80;44466 B14400.52;44628 B14400.71;44672 B14400.53;44390 B14400.85;44462 B14400.54;44632 B14400.108;44676 B14400.104;44632 B14400.110;44676 B14400.105;44714 B14400.73;44760 B14400.57"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12217 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-589399) 33554432, degreeTerms% "12217 1;12218 -1;37866 -1;43795 -1;38621 -2;44025 -2;41497 -1;44284 -1;38634 -1;44027 -1;41507 -2;44288 -2;42900 -1;44595 -1;44041 -1;44081 -1;44394 -2;44466 -2;44628 -1;44672 -1;44390 -1;44462 -1;44632 -2;44676 -2;44714 -1;44760 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12218 B14400.25;37866 B14400.88;43795 B14400.42;38621 B14400.66;44025 B14400.43;38621 B14400.78;44025 B14400.44;41497 B14400.67;44284 B14400.45;38634 B14400.84;44027 B14400.46;41507 B14400.68;44288 B14400.47;41507 B14400.79;44288 B14400.48;42900 B14400.69;44595 B14400.49;44041 B14400.112;44081 B14400.103;44394 B14400.70;44466 B14400.51;44394 B14400.80;44466 B14400.52;44628 B14400.71;44672 B14400.53;44390 B14400.85;44462 B14400.54;44632 B14400.108;44676 B14400.104;44632 B14400.110;44676 B14400.105;44714 B14400.73;44760 B14400.57"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03703 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1902651) 67108864, degreeTerms% "03703 1;03704 -1;12228 -1;14175 -1;14319 -2;15363 -2;15415 -1;15781 -1;14331 -1;15512 -1;15636 -2;15834 -2;15876 -1;15912 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03704 B14400.0;12228 B14400.89;14175 B14400.90;14319 B14400.91;15363 B14400.113;14319 B14400.9;15363 B14400.114;15415 B14400.11;15781 B14400.12;14331 B14400.21;15512 B14400.22;15636 B14400.23;15834 B14400.24;15636 B14400.13;15834 B14400.115;15876 B14400.15;15912 B14400.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03703 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-863405) 67108864, degreeTerms% "03703 1;03714 -1;09404 -1;14175 -1;11682 -2;15363 -2;11924 -1;15781 -1;14053 -1;15512 -1;15290 -2;15834 -2;15739 -1;15912 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03714 B14400.0;09404 B14400.96;11682 B14400.97;11682 B14400.2;11924 B14400.4;14053 B14400.18;15290 B14400.20;15290 B14400.116;15739 B14400.8;14175 B14400.90;15363 B14400.113;15363 B14400.114;15781 B14400.12;15512 B14400.22;15834 B14400.24;15834 B14400.115;15912 B14400.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03703 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-119443) 8388608, degreeTerms% "03703 1;03709 -1;09470 -1;14319 -1;11682 -1;15363 -1;11752 -1;15415 -1;11924 -1;15781 -1;14243 -1;15636 -1;15290 -1;15834 -1;15403 -1;15876 -1;15739 -1;15912 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03709 B14400.117;09470 B14400.118;11682 B14400.97;11752 B14400.3;11924 B14400.4;14243 B14400.19;15290 B14400.20;15403 B14400.7;15739 B14400.8;14319 B14400.91;15363 B14400.113;15415 B14400.11;15781 B14400.12;15636 B14400.23;15834 B14400.24;15876 B14400.15;15912 B14400.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-119443) 8388608, degreeTerms% "03703 1;03709 -1;09470 -1;14319 -1;11682 -1;15363 -1;11752 -1;15415 -1;11924 -1;15781 -1;14243 -1;15636 -1;15290 -1;15834 -1;15403 -1;15876 -1;15739 -1;15912 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03703 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1923701) 67108864, degreeTerms% "03703 1;03706 -1;12139 -1;14331 -1;14053 -1;15512 -1;14243 -2;15636 -2;15290 -2;15834 -2;15403 -1;15876 -1;15739 -1;15912 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03706 B14400.0;12139 B14400.17;14053 B14400.18;14243 B14400.19;15290 B14400.20;14243 B14400.5;15290 B14400.116;15403 B14400.7;15739 B14400.8;14331 B14400.21;15512 B14400.22;15636 B14400.23;15834 B14400.24;15636 B14400.13;15834 B14400.115;15876 B14400.15;15912 B14400.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12223 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3683837) 67108864, degreeTerms% "12223 1;12228 -1;21608 -1;23410 -1;23419 -2;31141 -2;31149 -1;38008 -1;23439 -1;31222 -1;31239 -2;38093 -2;38104 -1;43718 -1;43796 -1;44026 -1;44031 -2;44290 -2;44293 -1;44596 -1;44078 -1;44459 -1;44468 -2;44673 -2;44678 -1;44761 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12228 B14400.25;21608 B14400.26;23410 B14400.27;23419 B14400.28;31141 B14400.29;23419 B14400.30;31141 B14400.31;31149 B14400.32;38008 B14400.33;23439 B14400.34;31222 B14400.35;31239 B14400.36;38093 B14400.37;31239 B14400.38;38093 B14400.39;38104 B14400.40;43718 B14400.41;43796 B14400.42;44026 B14400.43;44031 B14400.44;44290 B14400.45;44031 B14400.46;44290 B14400.47;44293 B14400.48;44596 B14400.49;44078 B14400.50;44459 B14400.51;44468 B14400.52;44673 B14400.53;44468 B14400.54;44673 B14400.55;44678 B14400.119;44761 B14400.57"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12223 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-154597) 16777216, degreeTerms% "12223 1;12227 -1;22630 -1;23410 -1;28985 -2;31141 -2;35875 -1;38008 -1;30803 -1;31222 -1;37958 -2;38093 -2;43697 -1;43718 -1;38630 -1;44026 -1;41530 -2;44290 -2;42910 -1;44596 -1;44387 -1;44459 -1;44629 -2;44673 -2;44715 -1;44761 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12227 B14400.25;22630 B14400.58;23410 B14400.27;28985 B14400.59;31141 B14400.29;28985 B14400.60;31141 B14400.31;35875 B14400.61;38008 B14400.33;30803 B14400.62;31222 B14400.35;37958 B14400.63;38093 B14400.37;37958 B14400.64;38093 B14400.39;43697 B14400.65;43718 B14400.41;38630 B14400.66;44026 B14400.43;41530 B14400.67;44290 B14400.45;41530 B14400.68;44290 B14400.47;42910 B14400.69;44596 B14400.49;44387 B14400.70;44459 B14400.51;44629 B14400.71;44673 B14400.53;44629 B14400.72;44673 B14400.55;44715 B14400.73;44761 B14400.57"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12223 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-151625) 16777216, degreeTerms% "12223 1;12226 -1;22652 -1;23419 -1;28985 -1;31141 -1;29002 -1;31149 -1;35875 -1;38008 -1;30820 -1;31239 -1;37958 -1;38093 -1;37976 -1;38104 -1;43697 -1;43718 -1;38659 -1;44031 -1;41530 -1;44290 -1;41540 -1;44293 -1;42910 -1;44596 -1;44396 -1;44468 -1;44629 -1;44673 -1;44634 -1;44678 -1;44715 -1;44761 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12226 B14400.120;22652 B14400.74;23419 B14400.28;28985 B14400.59;31141 B14400.29;29002 B14400.75;31149 B14400.32;35875 B14400.61;38008 B14400.33;30820 B14400.76;31239 B14400.36;37958 B14400.63;38093 B14400.37;37976 B14400.77;38104 B14400.40;43697 B14400.65;43718 B14400.41;38659 B14400.78;44031 B14400.44;41530 B14400.67;44290 B14400.45;41540 B14400.79;44293 B14400.48;42910 B14400.69;44596 B14400.49;44396 B14400.80;44468 B14400.52;44629 B14400.71;44673 B14400.53;44634 B14400.121;44678 B14400.119;44715 B14400.73;44761 B14400.57"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-151625) 16777216, degreeTerms% "12223 1;12226 -1;22652 -1;23419 -1;28985 -1;31141 -1;29002 -1;31149 -1;35875 -1;38008 -1;30820 -1;31239 -1;37958 -1;38093 -1;37976 -1;38104 -1;43697 -1;43718 -1;38659 -1;44031 -1;41530 -1;44290 -1;41540 -1;44293 -1;42910 -1;44596 -1;44396 -1;44468 -1;44629 -1;44673 -1;44634 -1;44678 -1;44715 -1;44761 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12223 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2644193) 67108864, degreeTerms% "12223 1;12225 -1;23169 -1;23439 -1;30803 -1;31222 -1;30820 -2;31239 -2;37958 -2;38093 -2;37976 -1;38104 -1;43697 -1;43718 -1;44033 -1;44078 -1;44387 -1;44459 -1;44396 -2;44468 -2;44629 -2;44673 -2;44634 -1;44678 -1;44715 -1;44761 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12225 B14400.25;23169 B14400.86;23439 B14400.34;30803 B14400.62;31222 B14400.35;30820 B14400.76;31239 B14400.36;37958 B14400.63;38093 B14400.37;30820 B14400.83;31239 B14400.38;37958 B14400.64;38093 B14400.39;37976 B14400.77;38104 B14400.40;43697 B14400.65;43718 B14400.41;44033 B14400.87;44078 B14400.50;44387 B14400.70;44459 B14400.51;44396 B14400.80;44468 B14400.52;44629 B14400.71;44673 B14400.53;44396 B14400.85;44468 B14400.54;44629 B14400.72;44673 B14400.55;44634 B14400.121;44678 B14400.119;44715 B14400.73;44761 B14400.57"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12223 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-278515) 16777216, degreeTerms% "12223 1;12224 -1;37871 -1;43796 -1;38630 -1;44026 -1;38659 -2;44031 -2;41530 -2;44290 -2;41540 -1;44293 -1;42910 -1;44596 -1;44033 -1;44078 -1;44387 -1;44459 -1;44396 -2;44468 -2;44629 -2;44673 -2;44634 -1;44678 -1;44715 -1;44761 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12224 B14400.25;37871 B14400.88;43796 B14400.42;38630 B14400.66;44026 B14400.43;38659 B14400.78;44031 B14400.44;41530 B14400.67;44290 B14400.45;38659 B14400.84;44031 B14400.46;41530 B14400.68;44290 B14400.47;41540 B14400.79;44293 B14400.48;42910 B14400.69;44596 B14400.49;44033 B14400.87;44078 B14400.50;44387 B14400.70;44459 B14400.51;44396 B14400.80;44468 B14400.52;44629 B14400.71;44673 B14400.53;44396 B14400.85;44468 B14400.54;44629 B14400.72;44673 B14400.55;44634 B14400.121;44678 B14400.119;44715 B14400.73;44761 B14400.57"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03731 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1355527) 67108864, degreeTerms% "03731 1;03732 -1;12234 -1;14207 -2;15375 -1;14325 -1;15399 -2;15786 -1;14337 -1;15537 -2;15850 -1;15642 -1;15864 -2;15921 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03732 B14400.0;12234 B14400.89;14207 B14400.90;14207 B14400.91;15375 B14400.113;14325 B14400.9;15399 B14400.114;15399 B14400.122;15786 B14400.12;14337 B14400.21;15537 B14400.22;15537 B14400.23;15850 B14400.24;15642 B14400.13;15864 B14400.115;15864 B14400.123;15921 B14400.16"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03731 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-55241) 16777216, degreeTerms% "03731 1;03741 -1;09427 -1;14207 -1;11702 -1;15375 -1;11720 -1;15399 -1;11934 -1;15786 -1;14078 -1;15537 -1;15316 -1;15850 -1;15340 -1;15864 -1;15756 -1;15921 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03741 B14400.95;09427 B14400.96;11702 B14400.97;11720 B14400.2;11934 B14400.4;14078 B14400.18;15316 B14400.20;15340 B14400.116;15756 B14400.8;14207 B14400.90;15375 B14400.113;15399 B14400.114;15786 B14400.12;15537 B14400.22;15850 B14400.24;15864 B14400.115;15921 B14400.16"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14416
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14432

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03731 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-55241) 16777216, degreeTerms% "03731 1;03741 -1;09427 -1;14207 -1;11702 -1;15375 -1;11720 -1;15399 -1;11934 -1;15786 -1;14078 -1;15537 -1;15316 -1;15850 -1;15340 -1;15864 -1;15756 -1;15921 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03741 B14400.95;09427 B14400.96;11702 B14400.97;11720 B14400.2;11934 B14400.4;14078 B14400.18;15316 B14400.20;15340 B14400.116;15756 B14400.8;14207 B14400.90;15375 B14400.113;15399 B14400.114;15786 B14400.12;15537 B14400.22;15850 B14400.24;15864 B14400.115;15921 B14400.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03731 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-56923) 2097152, degreeTerms% "03731 1;03737 -1;09483 -1;14325 -1;11720 -2;15399 -2;11934 -1;15786 -1;14250 -1;15642 -1;15340 -2;15864 -2;15756 -1;15921 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03737 B14400.0;09483 B14400.1;11720 B14400.2;11720 B14400.3;11934 B14400.4;14250 B14400.5;15340 B14400.116;15340 B14400.124;15756 B14400.8;14325 B14400.9;15399 B14400.114;15399 B14400.122;15786 B14400.12;15642 B14400.13;15864 B14400.115;15864 B14400.123;15921 B14400.16"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03731 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-210637) 16777216, degreeTerms% "03731 1;03734 -1;12145 -1;14337 -1;14078 -2;15537 -2;15316 -1;15850 -1;14250 -1;15642 -1;15340 -2;15864 -2;15756 -1;15921 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03734 B14400.0;12145 B14400.17;14078 B14400.18;14078 B14400.19;15316 B14400.20;14250 B14400.5;15340 B14400.116;15340 B14400.124;15756 B14400.8;14337 B14400.21;15537 B14400.22;15537 B14400.23;15850 B14400.24;15642 B14400.13;15864 B14400.115;15864 B14400.123;15921 B14400.16"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12229 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-152279) 16777216, degreeTerms% "12229 1;12234 -1;21609 -1;23413 -2;31143 -1;23420 -1;31145 -2;38009 -1;23440 -1;31225 -2;38095 -1;31240 -1;38097 -2;43719 -1;43797 -1;44028 -2;44291 -1;44032 -1;44292 -2;44597 -1;44079 -1;44461 -2;44675 -1;44469 -1;44677 -2;44762 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12234 B14400.25;21609 B14400.26;23413 B14400.27;23413 B14400.28;31143 B14400.29;23420 B14400.30;31145 B14400.31;31145 B14400.32;38009 B14400.33;23440 B14400.34;31225 B14400.35;31225 B14400.36;38095 B14400.37;31240 B14400.38;38097 B14400.39;38097 B14400.40;43719 B14400.41;43797 B14400.42;44028 B14400.43;44028 B14400.44;44291 B14400.45;44032 B14400.46;44292 B14400.47;44292 B14400.48;44597 B14400.49;44079 B14400.50;44461 B14400.51;44461 B14400.52;44675 B14400.53;44469 B14400.54;44677 B14400.55;44677 B14400.119;44762 B14400.57"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12229 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (2625) 8388608, degreeTerms% "12229 1;12233 -1;22635 -1;23413 -1;28987 -1;31143 -1;28991 -1;31145 -1;35877 -1;38009 -1;30806 -1;31225 -1;37961 -1;38095 -1;37964 -1;38097 -1;43699 -1;43719 -1;38636 -1;44028 -1;41531 -1;44291 -1;41533 -1;44292 -1;42911 -1;44597 -1;44389 -1;44461 -1;44631 -1;44675 -1;44633 -1;44677 -1;44716 -1;44762 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12233 B14400.106;22635 B14400.58;23413 B14400.27;28987 B14400.59;31143 B14400.29;28991 B14400.60;31145 B14400.31;35877 B14400.61;38009 B14400.33;30806 B14400.62;31225 B14400.35;37961 B14400.63;38095 B14400.37;37964 B14400.64;38097 B14400.39;43699 B14400.65;43719 B14400.41;38636 B14400.66;44028 B14400.43;41531 B14400.67;44291 B14400.45;41533 B14400.68;44292 B14400.47;42911 B14400.69;44597 B14400.49;44389 B14400.70;44461 B14400.51;44631 B14400.71;44675 B14400.53;44633 B14400.72;44677 B14400.55;44716 B14400.73;44762 B14400.57"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (2625) 8388608, degreeTerms% "12229 1;12233 -1;22635 -1;23413 -1;28987 -1;31143 -1;28991 -1;31145 -1;35877 -1;38009 -1;30806 -1;31225 -1;37961 -1;38095 -1;37964 -1;38097 -1;43699 -1;43719 -1;38636 -1;44028 -1;41531 -1;44291 -1;41533 -1;44292 -1;42911 -1;44597 -1;44389 -1;44461 -1;44631 -1;44675 -1;44633 -1;44677 -1;44716 -1;44762 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12229 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1018833) 67108864, degreeTerms% "12229 1;12232 -1;22653 -1;23420 -1;28991 -2;31145 -2;35877 -1;38009 -1;30821 -1;31240 -1;37964 -2;38097 -2;43699 -1;43719 -1;38660 -1;44032 -1;41533 -2;44292 -2;42911 -1;44597 -1;44397 -1;44469 -1;44633 -2;44677 -2;44716 -1;44762 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12232 B14400.25;22653 B14400.82;23420 B14400.30;28991 B14400.60;31145 B14400.31;28991 B14400.75;31145 B14400.32;35877 B14400.61;38009 B14400.33;30821 B14400.83;31240 B14400.38;37964 B14400.64;38097 B14400.39;37964 B14400.77;38097 B14400.40;43699 B14400.65;43719 B14400.41;38660 B14400.84;44032 B14400.46;41533 B14400.68;44292 B14400.47;41533 B14400.79;44292 B14400.48;42911 B14400.69;44597 B14400.49;44397 B14400.85;44469 B14400.54;44633 B14400.72;44677 B14400.55;44633 B14400.121;44677 B14400.119;44716 B14400.73;44762 B14400.57"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12229 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (6461) 16777216, degreeTerms% "12229 1;12231 -1;23170 -1;23440 -1;30806 -2;31225 -2;37961 -1;38095 -1;30821 -1;31240 -1;37964 -2;38097 -2;43699 -1;43719 -1;44034 -1;44079 -1;44389 -2;44461 -2;44631 -1;44675 -1;44397 -1;44469 -1;44633 -2;44677 -2;44716 -1;44762 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12231 B14400.25;23170 B14400.86;23440 B14400.34;30806 B14400.62;31225 B14400.35;30806 B14400.76;31225 B14400.36;37961 B14400.63;38095 B14400.37;30821 B14400.83;31240 B14400.38;37964 B14400.64;38097 B14400.39;37964 B14400.77;38097 B14400.40;43699 B14400.65;43719 B14400.41;44034 B14400.87;44079 B14400.50;44389 B14400.70;44461 B14400.51;44389 B14400.80;44461 B14400.52;44631 B14400.71;44675 B14400.53;44397 B14400.85;44469 B14400.54;44633 B14400.72;44677 B14400.55;44633 B14400.121;44677 B14400.119;44716 B14400.73;44762 B14400.57"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12229 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-671091) 16777216, degreeTerms% "12229 1;12230 -1;37872 -1;43797 -1;38636 -2;44028 -2;41531 -1;44291 -1;38660 -1;44032 -1;41533 -2;44292 -2;42911 -1;44597 -1;44034 -1;44079 -1;44389 -2;44461 -2;44631 -1;44675 -1;44397 -1;44469 -1;44633 -2;44677 -2;44716 -1;44762 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12230 B14400.25;37872 B14400.88;43797 B14400.42;38636 B14400.66;44028 B14400.43;38636 B14400.78;44028 B14400.44;41531 B14400.67;44291 B14400.45;38660 B14400.84;44032 B14400.46;41533 B14400.68;44292 B14400.47;41533 B14400.79;44292 B14400.48;42911 B14400.69;44597 B14400.49;44034 B14400.87;44079 B14400.50;44389 B14400.70;44461 B14400.51;44389 B14400.80;44461 B14400.52;44631 B14400.71;44675 B14400.53;44397 B14400.85;44469 B14400.54;44633 B14400.72;44677 B14400.55;44633 B14400.121;44677 B14400.119;44716 B14400.73;44762 B14400.57"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03763 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-392745) 8388608, degreeTerms% "03763 1;03765 -1;12239 -1;14402 -1;14424 -3;15703 -3;15743 -3;15890 -3;15915 -1;15931 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03765 B14400.125;12239 B14400.126;14402 B14400.127;14424 B14400.128;15703 B14400.129;14424 B14400.130;15703 B14400.131;15743 B14400.132;15890 B14400.133;14424 B14400.134;15703 B14400.135;15743 B14400.136;15890 B14400.137;15743 B14400.138;15890 B14400.139;15915 B14400.140;15931 B14400.141"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03763 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-968675) 67108864, degreeTerms% "03763 1;03766 -1;12238 -1;14402 -1;14422 -3;15703 -3;15741 -3;15890 -3;15913 -1;15931 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03766 B14400.125;12238 B14400.142;14402 B14400.127;14422 B14400.143;15703 B14400.129;14422 B14400.144;15703 B14400.131;15741 B14400.145;15890 B14400.133;14422 B14400.146;15703 B14400.135;15741 B14400.147;15890 B14400.137;15741 B14400.148;15890 B14400.139;15913 B14400.149;15931 B14400.141"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03763 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-921693) 67108864, degreeTerms% "03763 1;03764 -1;12274 -1;14424 -1;14422 -1;15703 -1;14484 -2;15743 -2;15741 -2;15890 -2;15796 -1;15915 -1;15913 -1;15931 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03764 B14400.150;12274 B14400.151;14422 B14400.143;14424 B14400.128;15703 B14400.129;14484 B14400.152;15741 B14400.145;15743 B14400.132;15890 B14400.133;14484 B14400.153;15741 B14400.147;15743 B14400.136;15890 B14400.137;15796 B14400.154;15913 B14400.149;15915 B14400.140;15931 B14400.141"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-921693) 67108864, degreeTerms% "03763 1;03764 -1;12274 -1;14424 -1;14422 -1;15703 -1;14484 -2;15743 -2;15741 -2;15890 -2;15796 -1;15915 -1;15913 -1;15931 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def row13 : WeightedRow := ⟨mkRat (-921693) 67108864, degreeTerms% "03763 1;03764 -1;12274 -1;14424 -1;14422 -1;15703 -1;14484 -2;15743 -2;15741 -2;15890 -2;15796 -1;15915 -1;15913 -1;15931 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12235 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1559217) 33554432, degreeTerms% "12235 1;12239 -1;21610 -1;23448 -1;23455 -3;31246 -3;31257 -3;38106 -3;38114 -1;43720 -1;43803 -1;44114 -1;44121 -3;44527 -3;44538 -3;44725 -3;44736 -1;44781 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12239 B14400.142;21610 B14400.155;23448 B14400.156;23455 B14400.157;31246 B14400.158;23455 B14400.159;31246 B14400.160;31257 B14400.161;38106 B14400.162;23455 B14400.163;31246 B14400.164;31257 B14400.165;38106 B14400.166;31257 B14400.167;38106 B14400.168;38114 B14400.169;43720 B14400.170;43803 B14400.171;44114 B14400.172;44121 B14400.173;44527 B14400.174;44121 B14400.175;44527 B14400.176;44538 B14400.177;44725 B14400.178;44121 B14400.179;44527 B14400.180;44538 B14400.181;44725 B14400.182;44538 B14400.183;44725 B14400.184;44736 B14400.185;44781 B14400.186"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12235 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (939549) 67108864, degreeTerms% "12235 1;12238 -1;23182 -1;23448 -1;30827 -3;31246 -3;37979 -3;38106 -3;43703 -1;43720 -1;44084 -1;44114 -1;44472 -3;44527 -3;44679 -3;44725 -3;44763 -1;44781 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12238 B14400.142;23182 B14400.187;23448 B14400.156;30827 B14400.188;31246 B14400.158;30827 B14400.189;31246 B14400.160;37979 B14400.190;38106 B14400.162;30827 B14400.191;31246 B14400.164;37979 B14400.192;38106 B14400.166;37979 B14400.193;38106 B14400.168;43703 B14400.194;43720 B14400.170;44084 B14400.195;44114 B14400.172;44472 B14400.196;44527 B14400.174;44472 B14400.197;44527 B14400.176;44679 B14400.198;44725 B14400.178;44472 B14400.199;44527 B14400.180;44679 B14400.200;44725 B14400.182;44679 B14400.201;44725 B14400.184;44763 B14400.202;44781 B14400.186"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14432
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14448

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12235 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-55893) 67108864, degreeTerms% "12235 1;12237 -1;23186 -1;23455 -1;30827 -1;31246 -1;30837 -2;31257 -2;37979 -2;38106 -2;37989 -1;38114 -1;43703 -1;43720 -1;44089 -1;44121 -1;44472 -1;44527 -1;44483 -2;44538 -2;44679 -2;44725 -2;44690 -1;44736 -1;44763 -1;44781 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12237 B14400.203;23186 B14400.204;23455 B14400.157;30827 B14400.188;31246 B14400.158;30837 B14400.205;31257 B14400.161;37979 B14400.190;38106 B14400.162;30837 B14400.206;31257 B14400.165;37979 B14400.192;38106 B14400.166;37989 B14400.207;38114 B14400.169;43703 B14400.194;43720 B14400.170;44089 B14400.208;44121 B14400.173;44472 B14400.196;44527 B14400.174;44483 B14400.209;44538 B14400.177;44679 B14400.198;44725 B14400.178;44483 B14400.210;44538 B14400.181;44679 B14400.200;44725 B14400.182;44690 B14400.211;44736 B14400.185;44763 B14400.202;44781 B14400.186"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-55893) 67108864, degreeTerms% "12235 1;12237 -1;23186 -1;23455 -1;30827 -1;31246 -1;30837 -2;31257 -2;37979 -2;38106 -2;37989 -1;38114 -1;43703 -1;43720 -1;44089 -1;44121 -1;44472 -1;44527 -1;44483 -2;44538 -2;44679 -2;44725 -2;44690 -1;44736 -1;44763 -1;44781 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def row2 : WeightedRow := ⟨mkRat (-55893) 67108864, degreeTerms% "12235 1;12237 -1;23186 -1;23455 -1;30827 -1;31246 -1;30837 -2;31257 -2;37979 -2;38106 -2;37989 -1;38114 -1;43703 -1;43720 -1;44089 -1;44121 -1;44472 -1;44527 -1;44483 -2;44538 -2;44679 -2;44725 -2;44690 -1;44736 -1;44763 -1;44781 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12235 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2284125) 67108864, degreeTerms% "12235 1;12236 -1;43651 -1;43803 -1;44084 -1;44114 -1;44089 -3;44121 -3;44472 -3;44527 -3;44483 -3;44538 -3;44679 -3;44725 -3;44690 -1;44736 -1;44763 -1;44781 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12236 B14400.142;43651 B14400.212;43803 B14400.171;44084 B14400.195;44114 B14400.172;44089 B14400.208;44121 B14400.173;44472 B14400.196;44527 B14400.174;44089 B14400.213;44121 B14400.175;44472 B14400.197;44527 B14400.176;44483 B14400.209;44538 B14400.177;44679 B14400.198;44725 B14400.178;44089 B14400.214;44121 B14400.179;44472 B14400.199;44527 B14400.180;44483 B14400.210;44538 B14400.181;44679 B14400.200;44725 B14400.182;44483 B14400.215;44538 B14400.183;44679 B14400.201;44725 B14400.184;44690 B14400.211;44736 B14400.185;44763 B14400.202;44781 B14400.186"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03775 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1423191) 67108864, degreeTerms% "03775 1;03778 -1;12244 -1;14408 -2;15708 -1;14430 -2;15715 -4;15895 -2;15748 -1;15901 -2;15935 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03778 B14400.125;12244 B14400.142;14408 B14400.127;14408 B14400.143;15708 B14400.129;14430 B14400.144;15715 B14400.131;15715 B14400.145;15895 B14400.133;14430 B14400.146;15715 B14400.135;15715 B14400.147;15895 B14400.137;15748 B14400.148;15901 B14400.139;15901 B14400.149;15935 B14400.141"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03775 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-363039) 33554432, degreeTerms% "03775 1;03777 -1;12254 -1;14408 -1;14440 -1;15708 -1;14457 -2;15715 -2;15758 -2;15895 -2;15776 -1;15901 -1;15922 -1;15935 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03777 B14400.216;12254 B14400.126;14408 B14400.127;14440 B14400.128;15708 B14400.129;14457 B14400.130;15715 B14400.131;15758 B14400.132;15895 B14400.133;14457 B14400.134;15715 B14400.135;15758 B14400.136;15895 B14400.137;15776 B14400.138;15901 B14400.139;15922 B14400.140;15935 B14400.141"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-363039) 33554432, degreeTerms% "03775 1;03777 -1;12254 -1;14408 -1;14440 -1;15708 -1;14457 -2;15715 -2;15758 -2;15895 -2;15776 -1;15901 -1;15922 -1;15935 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03775 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-760669) 33554432, degreeTerms% "03775 1;03776 -1;12280 -1;14430 -1;14457 -2;15715 -2;15758 -1;15895 -1;14489 -1;15748 -1;15776 -2;15901 -2;15922 -1;15935 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03776 B14400.217;12280 B14400.218;14430 B14400.144;14457 B14400.130;15715 B14400.131;14457 B14400.152;15715 B14400.145;15758 B14400.132;15895 B14400.133;14489 B14400.219;15748 B14400.148;15776 B14400.138;15901 B14400.139;15776 B14400.154;15901 B14400.149;15922 B14400.140;15935 B14400.141"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-760669) 33554432, degreeTerms% "03775 1;03776 -1;12280 -1;14430 -1;14457 -2;15715 -2;15758 -1;15895 -1;14489 -1;15748 -1;15776 -2;15901 -2;15922 -1;15935 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12240 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (300801) 67108864, degreeTerms% "12240 1;12244 -1;21611 -1;23449 -2;31247 -1;23456 -2;31248 -4;38107 -2;31258 -1;38108 -2;43721 -1;43804 -1;44115 -2;44528 -1;44122 -2;44529 -4;44726 -2;44539 -1;44727 -2;44782 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12244 B14400.142;21611 B14400.155;23449 B14400.156;23449 B14400.157;31247 B14400.158;23456 B14400.159;31248 B14400.160;31248 B14400.161;38107 B14400.162;23456 B14400.163;31248 B14400.164;31248 B14400.165;38107 B14400.166;31258 B14400.167;38108 B14400.168;38108 B14400.169;43721 B14400.170;43804 B14400.171;44115 B14400.172;44115 B14400.173;44528 B14400.174;44122 B14400.175;44529 B14400.176;44529 B14400.177;44726 B14400.178;44122 B14400.179;44529 B14400.180;44529 B14400.181;44726 B14400.182;44539 B14400.183;44727 B14400.184;44727 B14400.185;44782 B14400.186"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12240 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (245147) 33554432, degreeTerms% "12240 1;12243 -1;23183 -1;23449 -1;30828 -1;31247 -1;30829 -2;31248 -2;37980 -2;38107 -2;37981 -1;38108 -1;43704 -1;43721 -1;44085 -1;44115 -1;44473 -1;44528 -1;44474 -2;44529 -2;44680 -2;44726 -2;44681 -1;44727 -1;44764 -1;44782 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12243 B14400.220;23183 B14400.187;23449 B14400.156;30828 B14400.188;31247 B14400.158;30829 B14400.189;31248 B14400.160;37980 B14400.190;38107 B14400.162;30829 B14400.191;31248 B14400.164;37980 B14400.192;38107 B14400.166;37981 B14400.193;38108 B14400.168;43704 B14400.194;43721 B14400.170;44085 B14400.221;44115 B14400.172;44473 B14400.196;44528 B14400.174;44474 B14400.197;44529 B14400.176;44680 B14400.198;44726 B14400.178;44474 B14400.199;44529 B14400.180;44680 B14400.200;44726 B14400.182;44681 B14400.201;44727 B14400.184;44764 B14400.202;44782 B14400.186"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (245147) 33554432, degreeTerms% "12240 1;12243 -1;23183 -1;23449 -1;30828 -1;31247 -1;30829 -2;31248 -2;37980 -2;38107 -2;37981 -1;38108 -1;43704 -1;43721 -1;44085 -1;44115 -1;44473 -1;44528 -1;44474 -2;44529 -2;44680 -2;44726 -2;44681 -1;44727 -1;44764 -1;44782 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12240 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (160747) 16777216, degreeTerms% "12240 1;12242 -1;23187 -1;23456 -1;30829 -2;31248 -2;37980 -1;38107 -1;30838 -1;31258 -1;37981 -2;38108 -2;43704 -1;43721 -1;44090 -1;44122 -1;44474 -2;44529 -2;44680 -1;44726 -1;44484 -1;44539 -1;44681 -2;44727 -2;44764 -1;44782 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12242 B14400.222;23187 B14400.223;23456 B14400.159;30829 B14400.189;31248 B14400.160;30829 B14400.205;31248 B14400.161;37980 B14400.190;38107 B14400.162;30838 B14400.224;31258 B14400.167;37981 B14400.193;38108 B14400.168;37981 B14400.207;38108 B14400.169;43704 B14400.194;43721 B14400.170;44090 B14400.213;44122 B14400.175;44474 B14400.197;44529 B14400.176;44474 B14400.209;44529 B14400.177;44680 B14400.198;44726 B14400.178;44484 B14400.215;44539 B14400.183;44681 B14400.201;44727 B14400.184;44681 B14400.211;44727 B14400.185;44764 B14400.202;44782 B14400.186"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (160747) 16777216, degreeTerms% "12240 1;12242 -1;23187 -1;23456 -1;30829 -2;31248 -2;37980 -1;38107 -1;30838 -1;31258 -1;37981 -2;38108 -2;43704 -1;43721 -1;44090 -1;44122 -1;44474 -2;44529 -2;44680 -1;44726 -1;44484 -1;44539 -1;44681 -2;44727 -2;44764 -1;44782 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12240 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-655821) 16777216, degreeTerms% "12240 1;12241 -1;43652 -1;43804 -1;44085 -2;44115 -2;44473 -1;44528 -1;44090 -2;44122 -2;44474 -4;44529 -4;44680 -2;44726 -2;44484 -1;44539 -1;44681 -2;44727 -2;44764 -1;44782 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12241 B14400.142;43652 B14400.212;43804 B14400.171;44085 B14400.221;44115 B14400.172;44085 B14400.208;44115 B14400.173;44473 B14400.196;44528 B14400.174;44090 B14400.213;44122 B14400.175;44474 B14400.197;44529 B14400.176;44474 B14400.209;44529 B14400.177;44680 B14400.198;44726 B14400.178;44090 B14400.214;44122 B14400.179;44474 B14400.199;44529 B14400.180;44474 B14400.210;44529 B14400.181;44680 B14400.200;44726 B14400.182;44484 B14400.215;44539 B14400.183;44681 B14400.201;44727 B14400.184;44681 B14400.211;44727 B14400.185;44764 B14400.202;44782 B14400.186"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12245 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-94273) 16777216, degreeTerms% "12245 1;12249 -1;21612 -1;23451 -1;23458 -3;31250 -3;31260 -3;38109 -3;38116 -1;43722 -1;43799 -1;44116 -1;44123 -3;44530 -3;44540 -3;44728 -3;44737 -1;44783 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12249 B14400.142;21612 B14400.155;23451 B14400.156;23458 B14400.157;31250 B14400.158;23458 B14400.159;31250 B14400.160;31260 B14400.161;38109 B14400.162;23458 B14400.163;31250 B14400.164;31260 B14400.165;38109 B14400.166;31260 B14400.167;38109 B14400.168;38116 B14400.169;43722 B14400.170;43799 B14400.171;44116 B14400.172;44123 B14400.173;44530 B14400.174;44123 B14400.175;44530 B14400.176;44540 B14400.177;44728 B14400.178;44123 B14400.179;44530 B14400.180;44540 B14400.181;44728 B14400.182;44540 B14400.183;44728 B14400.184;44737 B14400.185;44783 B14400.186"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14448
end
