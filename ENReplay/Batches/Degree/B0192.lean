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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayDegreeMaskMoves.Rows12288
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887
public import ENReplay.Keys.P019
public import ENReplay.Keys.P032
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P050
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P057
public import ENReplay.Keys.P061
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915
public import ENReplay.Keys.P033
public import ENReplay.Keys.P044
public import ENReplay.Keys.P049
public import ENReplay.Keys.P060

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows12288

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10197 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2439963) 67108864, degreeTerms% "10197 1;10202 -1;19568 -1;20354 -1;21160 -1;21255 -1;28416 -1;28902 -1;31505 -1;31621 -1;29155 -1;29894 -1;33500 -1;33813 -1;37372 -1;37483 -1;39583 -1;39779 -1;32319 -1;32515 -1;33506 -1;33819 -1;38591 -1;38711 -1;39588 -1;39784 -1;41053 -1;41113 -1;41401 -1;41458 -1;41721 -1;41826 -1;41864 -1;41904 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10202 B12288.0;19568 B12288.1;20354 B12288.2;21160 B12288.3;21255 B12288.4;28416 B12288.5;28902 B12288.6;31505 B12288.7;31621 B12288.8;29155 B12288.9;29894 B12288.10;33500 B12288.11;33813 B12288.12;37372 B12288.13;37483 B12288.14;39583 B12288.15;39779 B12288.16;32319 B12288.17;32515 B12288.18;33506 B12288.19;33819 B12288.20;38591 B12288.21;38711 B12288.22;39588 B12288.23;39784 B12288.24;41053 B12288.25;41113 B12288.26;41401 B12288.27;41458 B12288.28;41721 B12288.29;41826 B12288.30;41864 B12288.31;41904 B12288.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10197 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (102821) 67108864, degreeTerms% "10197 1;10201 -1;19575 -1;20357 -1;21160 -1;21255 -1;28424 -1;28910 -1;31505 -1;31621 -1;32312 -1;32510 -1;33500 -1;33813 -1;38586 -1;38708 -1;39583 -1;39779 -1;29174 -1;29899 -1;33506 -1;33819 -1;37381 -1;37486 -1;39588 -1;39784 -1;41059 -1;41118 -1;41401 -1;41458 -1;41723 -1;41828 -1;41864 -1;41904 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10201 B12288.0;19575 B12288.33;20357 B12288.34;21160 B12288.3;21255 B12288.4;28424 B12288.35;28910 B12288.36;31505 B12288.7;31621 B12288.8;32312 B12288.37;32510 B12288.38;33500 B12288.11;33813 B12288.12;38586 B12288.39;38708 B12288.40;39583 B12288.15;39779 B12288.16;29174 B12288.41;29899 B12288.42;33506 B12288.19;33819 B12288.20;37381 B12288.43;37486 B12288.44;39588 B12288.23;39784 B12288.24;41059 B12288.45;41118 B12288.46;41401 B12288.27;41458 B12288.28;41723 B12288.47;41828 B12288.48;41864 B12288.31;41904 B12288.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10197 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-275967) 67108864, degreeTerms% "10197 1;10200 -1;24251 -1;25050 -1;28416 -1;28902 -1;28424 -1;28910 -1;31505 -1;31621 -1;32723 -1;35127 -1;37372 -1;37483 -1;38586 -1;38708 -1;39583 -1;39779 -1;32737 -1;35133 -1;38591 -1;38711 -1;37381 -1;37486 -1;39588 -1;39784 -1;41163 -1;41486 -1;41721 -1;41826 -1;41723 -1;41828 -1;41864 -1;41904 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10200 B12288.0;24251 B12288.49;25050 B12288.50;28416 B12288.5;28902 B12288.6;28424 B12288.35;28910 B12288.36;31505 B12288.7;31621 B12288.8;32723 B12288.51;35127 B12288.52;37372 B12288.13;37483 B12288.14;38586 B12288.39;38708 B12288.40;39583 B12288.15;39779 B12288.16;32737 B12288.53;35133 B12288.54;38591 B12288.21;38711 B12288.22;37381 B12288.43;37486 B12288.44;39588 B12288.23;39784 B12288.24;41163 B12288.55;41486 B12288.56;41721 B12288.29;41826 B12288.30;41723 B12288.47;41828 B12288.48;41864 B12288.31;41904 B12288.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10197 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2450699) 67108864, degreeTerms% "10197 1;10199 -1;26558 -1;27719 -1;29155 -1;29894 -1;32312 -1;32510 -1;33500 -1;33813 -1;32723 -1;35127 -1;37372 -1;37483 -1;38586 -1;38708 -1;39583 -1;39779 -1;38814 -1;40910 -1;41053 -1;41113 -1;41059 -1;41118 -1;41401 -1;41458 -1;41163 -1;41486 -1;41721 -1;41826 -1;41723 -1;41828 -1;41864 -1;41904 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10199 B12288.0;26558 B12288.57;27719 B12288.58;29155 B12288.9;29894 B12288.10;32312 B12288.37;32510 B12288.38;33500 B12288.11;33813 B12288.12;32723 B12288.51;35127 B12288.52;37372 B12288.13;37483 B12288.14;38586 B12288.39;38708 B12288.40;39583 B12288.15;39779 B12288.16;38814 B12288.59;40910 B12288.60;41053 B12288.25;41113 B12288.26;41059 B12288.45;41118 B12288.46;41401 B12288.27;41458 B12288.28;41163 B12288.55;41486 B12288.56;41721 B12288.29;41826 B12288.30;41723 B12288.47;41828 B12288.48;41864 B12288.31;41904 B12288.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10197 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (110003) 67108864, degreeTerms% "10197 1;10198 -1;26595 -1;27724 -1;32319 -1;32515 -1;29174 -1;29899 -1;33506 -1;33819 -1;32737 -1;35133 -1;38591 -1;38711 -1;37381 -1;37486 -1;39588 -1;39784 -1;38814 -1;40910 -1;41053 -1;41113 -1;41059 -1;41118 -1;41401 -1;41458 -1;41163 -1;41486 -1;41721 -1;41826 -1;41723 -1;41828 -1;41864 -1;41904 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10198 B12288.0;26595 B12288.61;27724 B12288.62;32319 B12288.17;32515 B12288.18;29174 B12288.41;29899 B12288.42;33506 B12288.19;33819 B12288.20;32737 B12288.53;35133 B12288.54;38591 B12288.21;38711 B12288.22;37381 B12288.43;37486 B12288.44;39588 B12288.23;39784 B12288.24;38814 B12288.59;40910 B12288.60;41053 B12288.25;41113 B12288.26;41059 B12288.45;41118 B12288.46;41401 B12288.27;41458 B12288.28;41163 B12288.55;41486 B12288.56;41721 B12288.29;41826 B12288.30;41723 B12288.47;41828 B12288.48;41864 B12288.31;41904 B12288.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10204 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1258299) 67108864, degreeTerms% "10204 1;10210 -1;18372 -1;20355 -1;20361 -1;21256 -1;25053 -1;28909 -1;28916 -1;31623 -1;27722 -1;29897 -1;32513 -1;33816 -1;35137 -1;37484 -1;38709 -1;39780 -1;27717 -1;32517 -1;29900 -1;33825 -1;35134 -1;38720 -1;37494 -1;39800 -1;40907 -1;41115 -1;41119 -1;41459 -1;41489 -1;41827 -1;41832 -1;41905 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10210 B12288.0;18372 B12288.63;20355 B12288.2;20361 B12288.34;21256 B12288.4;25053 B12288.50;28909 B12288.6;28916 B12288.36;31623 B12288.8;27722 B12288.58;29897 B12288.64;32513 B12288.38;33816 B12288.12;35137 B12288.52;37484 B12288.14;38709 B12288.40;39780 B12288.16;27717 B12288.65;32517 B12288.18;29900 B12288.42;33825 B12288.20;35134 B12288.54;38720 B12288.22;37494 B12288.44;39800 B12288.24;40907 B12288.66;41115 B12288.26;41119 B12288.46;41459 B12288.28;41489 B12288.67;41827 B12288.30;41832 B12288.48;41905 B12288.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10204 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-960135) 67108864, degreeTerms% "10204 1;10209 -1;19569 -1;20355 -1;21165 -1;21256 -1;28423 -1;28909 -1;31512 -1;31623 -1;29167 -1;29897 -1;33503 -1;33816 -1;37379 -1;37484 -1;39584 -1;39780 -1;32321 -1;32517 -1;33512 -1;33825 -1;38604 -1;38720 -1;39604 -1;39800 -1;41055 -1;41115 -1;41402 -1;41459 -1;41722 -1;41827 -1;41865 -1;41905 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10209 B12288.0;19569 B12288.1;20355 B12288.2;21165 B12288.3;21256 B12288.4;28423 B12288.5;28909 B12288.6;31512 B12288.7;31623 B12288.8;29167 B12288.9;29897 B12288.64;33503 B12288.11;33816 B12288.12;37379 B12288.13;37484 B12288.14;39584 B12288.15;39780 B12288.16;32321 B12288.17;32517 B12288.18;33512 B12288.19;33825 B12288.20;38604 B12288.21;38720 B12288.22;39604 B12288.23;39800 B12288.24;41055 B12288.25;41115 B12288.26;41402 B12288.27;41459 B12288.28;41722 B12288.29;41827 B12288.30;41865 B12288.31;41905 B12288.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10204 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-251437) 16777216, degreeTerms% "10204 1;10208 -1;19604 -1;20361 -1;21165 -1;21256 -1;28430 -1;28916 -1;31512 -1;31623 -1;32316 -1;32513 -1;33503 -1;33816 -1;38589 -1;38709 -1;39584 -1;39780 -1;29197 -1;29900 -1;33512 -1;33825 -1;37393 -1;37494 -1;39604 -1;39800 -1;41067 -1;41119 -1;41402 -1;41459 -1;41727 -1;41832 -1;41865 -1;41905 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10208 B12288.0;19604 B12288.33;20361 B12288.34;21165 B12288.3;21256 B12288.4;28430 B12288.35;28916 B12288.36;31512 B12288.7;31623 B12288.8;32316 B12288.37;32513 B12288.38;33503 B12288.11;33816 B12288.12;38589 B12288.39;38709 B12288.40;39584 B12288.15;39780 B12288.16;29197 B12288.41;29900 B12288.42;33512 B12288.19;33825 B12288.20;37393 B12288.43;37494 B12288.44;39604 B12288.23;39800 B12288.24;41067 B12288.45;41119 B12288.46;41402 B12288.27;41459 B12288.28;41727 B12288.47;41832 B12288.48;41865 B12288.31;41905 B12288.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10204 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1070137) 67108864, degreeTerms% "10204 1;10207 -1;24266 -1;25053 -1;28423 -1;28909 -1;28430 -1;28916 -1;31512 -1;31623 -1;32773 -1;35137 -1;37379 -1;37484 -1;38589 -1;38709 -1;39584 -1;39780 -1;32753 -1;35134 -1;38604 -1;38720 -1;37393 -1;37494 -1;39604 -1;39800 -1;41184 -1;41489 -1;41722 -1;41827 -1;41727 -1;41832 -1;41865 -1;41905 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10207 B12288.0;24266 B12288.49;25053 B12288.50;28423 B12288.5;28909 B12288.6;28430 B12288.35;28916 B12288.36;31512 B12288.7;31623 B12288.8;32773 B12288.51;35137 B12288.52;37379 B12288.13;37484 B12288.14;38589 B12288.39;38709 B12288.40;39584 B12288.15;39780 B12288.16;32753 B12288.53;35134 B12288.54;38604 B12288.21;38720 B12288.22;37393 B12288.43;37494 B12288.44;39604 B12288.23;39800 B12288.24;41184 B12288.68;41489 B12288.67;41722 B12288.29;41827 B12288.30;41727 B12288.47;41832 B12288.48;41865 B12288.31;41905 B12288.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10204 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-615131) 67108864, degreeTerms% "10204 1;10206 -1;26594 -1;27722 -1;29167 -1;29897 -1;32316 -1;32513 -1;33503 -1;33816 -1;32773 -1;35137 -1;37379 -1;37484 -1;38589 -1;38709 -1;39584 -1;39780 -1;38807 -1;40907 -1;41055 -1;41115 -1;41067 -1;41119 -1;41402 -1;41459 -1;41184 -1;41489 -1;41722 -1;41827 -1;41727 -1;41832 -1;41865 -1;41905 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10206 B12288.0;26594 B12288.57;27722 B12288.58;29167 B12288.9;29897 B12288.64;32316 B12288.37;32513 B12288.38;33503 B12288.11;33816 B12288.12;32773 B12288.51;35137 B12288.52;37379 B12288.13;37484 B12288.14;38589 B12288.39;38709 B12288.40;39584 B12288.15;39780 B12288.16;38807 B12288.69;40907 B12288.66;41055 B12288.25;41115 B12288.26;41067 B12288.45;41119 B12288.46;41402 B12288.27;41459 B12288.28;41184 B12288.68;41489 B12288.67;41722 B12288.29;41827 B12288.30;41727 B12288.47;41832 B12288.48;41865 B12288.31;41905 B12288.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10204 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1014781) 67108864, degreeTerms% "10204 1;10205 -1;26552 -1;27717 -1;32321 -1;32517 -1;29197 -1;29900 -1;33512 -1;33825 -1;32753 -1;35134 -1;38604 -1;38720 -1;37393 -1;37494 -1;39604 -1;39800 -1;38807 -1;40907 -1;41055 -1;41115 -1;41067 -1;41119 -1;41402 -1;41459 -1;41184 -1;41489 -1;41722 -1;41827 -1;41727 -1;41832 -1;41865 -1;41905 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10205 B12288.0;26552 B12288.61;27717 B12288.65;32321 B12288.17;32517 B12288.18;29197 B12288.41;29900 B12288.42;33512 B12288.19;33825 B12288.20;32753 B12288.53;35134 B12288.54;38604 B12288.21;38720 B12288.22;37393 B12288.43;37494 B12288.44;39604 B12288.23;39800 B12288.24;38807 B12288.69;40907 B12288.66;41055 B12288.25;41115 B12288.26;41067 B12288.45;41119 B12288.46;41402 B12288.27;41459 B12288.28;41184 B12288.68;41489 B12288.67;41722 B12288.29;41827 B12288.30;41727 B12288.47;41832 B12288.48;41865 B12288.31;41905 B12288.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10211 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1049779) 67108864, degreeTerms% "10211 1;10215 -1;18373 -1;20358 -2;21257 -1;25054 -1;28911 -2;31624 -1;27720 -2;29898 -2;32514 -2;33818 -2;35136 -2;37487 -2;38712 -2;39785 -2;40909 -1;41117 -2;41460 -1;41490 -1;41829 -2;41906 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10215 B12288.70;18373 B12288.63;20358 B12288.2;20358 B12288.34;21257 B12288.4;25054 B12288.50;28911 B12288.6;28911 B12288.36;31624 B12288.8;27720 B12288.71;29898 B12288.64;32514 B12288.38;33818 B12288.12;35136 B12288.52;37487 B12288.14;38712 B12288.40;39785 B12288.16;27720 B12288.65;32514 B12288.18;29898 B12288.42;33818 B12288.20;35136 B12288.54;38712 B12288.22;37487 B12288.44;39785 B12288.24;40909 B12288.72;41117 B12288.26;41117 B12288.46;41460 B12288.28;41490 B12288.56;41829 B12288.30;41829 B12288.48;41906 B12288.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10211 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-458441) 16777216, degreeTerms% "10211 1;10214 -1;19576 -1;20358 -1;21166 -1;21257 -1;28425 -1;28911 -1;31513 -1;31624 -1;29172 -1;29898 -1;33505 -2;33818 -2;37383 -1;37487 -1;39589 -2;39785 -2;32317 -1;32514 -1;38592 -1;38712 -1;41058 -1;41117 -1;41403 -1;41460 -1;41724 -1;41829 -1;41866 -1;41906 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10214 B12288.70;19576 B12288.1;20358 B12288.2;21166 B12288.3;21257 B12288.4;28425 B12288.5;28911 B12288.6;31513 B12288.7;31624 B12288.8;29172 B12288.9;29898 B12288.64;33505 B12288.11;33818 B12288.12;37383 B12288.13;37487 B12288.14;39589 B12288.15;39785 B12288.16;32317 B12288.17;32514 B12288.18;33505 B12288.19;33818 B12288.20;38592 B12288.21;38712 B12288.22;39589 B12288.23;39785 B12288.24;41058 B12288.25;41117 B12288.26;41403 B12288.27;41460 B12288.28;41724 B12288.29;41829 B12288.30;41866 B12288.31;41906 B12288.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10211 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-458441) 16777216, degreeTerms% "10211 1;10214 -1;19576 -1;20358 -1;21166 -1;21257 -1;28425 -1;28911 -1;31513 -1;31624 -1;32317 -1;32514 -1;33505 -2;33818 -2;38592 -1;38712 -1;39589 -2;39785 -2;29172 -1;29898 -1;37383 -1;37487 -1;41058 -1;41117 -1;41403 -1;41460 -1;41724 -1;41829 -1;41866 -1;41906 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10214 B12288.70;19576 B12288.1;20358 B12288.2;21166 B12288.3;21257 B12288.4;28425 B12288.5;28911 B12288.6;31513 B12288.7;31624 B12288.8;29172 B12288.9;29898 B12288.64;33505 B12288.11;33818 B12288.12;37383 B12288.13;37487 B12288.14;39589 B12288.15;39785 B12288.16;32317 B12288.17;32514 B12288.18;33505 B12288.19;33818 B12288.20;38592 B12288.21;38712 B12288.22;39589 B12288.23;39785 B12288.24;41058 B12288.25;41117 B12288.26;41403 B12288.27;41460 B12288.28;41724 B12288.29;41829 B12288.30;41866 B12288.31;41906 B12288.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10211 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-620483) 16777216, degreeTerms% "10211 1;10213 -1;24267 -1;25054 -1;28425 -2;28911 -2;31513 -1;31624 -1;32758 -2;35136 -2;37383 -2;37487 -2;38592 -2;38712 -2;39589 -2;39785 -2;41185 -1;41490 -1;41724 -2;41829 -2;41866 -1;41906 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10213 B12288.70;24267 B12288.49;25054 B12288.50;28425 B12288.5;28911 B12288.6;28425 B12288.35;28911 B12288.36;31513 B12288.7;31624 B12288.8;32758 B12288.51;35136 B12288.52;37383 B12288.13;37487 B12288.14;38592 B12288.39;38712 B12288.40;39589 B12288.15;39785 B12288.16;32758 B12288.53;35136 B12288.54;38592 B12288.21;38712 B12288.22;37383 B12288.43;37487 B12288.44;39589 B12288.23;39785 B12288.24;41185 B12288.55;41490 B12288.56;41724 B12288.29;41829 B12288.30;41724 B12288.47;41829 B12288.48;41866 B12288.31;41906 B12288.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10211 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-36471) 2097152, degreeTerms% "10211 1;10212 -1;26559 -1;27720 -1;29172 -1;29898 -1;32317 -1;32514 -1;33505 -1;33818 -1;32758 -1;35136 -1;37383 -1;37487 -1;38592 -1;38712 -1;39589 -1;39785 -1;38809 -1;40909 -1;41058 -2;41117 -2;41403 -1;41460 -1;41185 -1;41490 -1;41724 -2;41829 -2;41866 -1;41906 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10212 B12288.70;26559 B12288.57;27720 B12288.71;29172 B12288.9;29898 B12288.64;32317 B12288.37;32514 B12288.38;33505 B12288.11;33818 B12288.12;32758 B12288.51;35136 B12288.52;37383 B12288.13;37487 B12288.14;38592 B12288.39;38712 B12288.40;39589 B12288.15;39785 B12288.16;38809 B12288.59;40909 B12288.72;41058 B12288.25;41117 B12288.26;41058 B12288.45;41117 B12288.46;41403 B12288.27;41460 B12288.28;41185 B12288.55;41490 B12288.56;41724 B12288.29;41829 B12288.30;41724 B12288.47;41829 B12288.48;41866 B12288.31;41906 B12288.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12288
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12304

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10211 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-36471) 2097152, degreeTerms% "10211 1;10212 -1;26559 -1;27720 -1;32317 -1;32514 -1;29172 -1;29898 -1;33505 -1;33818 -1;32758 -1;35136 -1;38592 -1;38712 -1;37383 -1;37487 -1;39589 -1;39785 -1;38809 -1;40909 -1;41058 -2;41117 -2;41403 -1;41460 -1;41185 -1;41490 -1;41724 -2;41829 -2;41866 -1;41906 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10212 B12288.70;26559 B12288.57;27720 B12288.71;29172 B12288.9;29898 B12288.64;32317 B12288.37;32514 B12288.38;33505 B12288.11;33818 B12288.12;32758 B12288.51;35136 B12288.52;37383 B12288.13;37487 B12288.14;38592 B12288.39;38712 B12288.40;39589 B12288.15;39785 B12288.16;38809 B12288.59;40909 B12288.72;41058 B12288.25;41117 B12288.26;41058 B12288.45;41117 B12288.46;41403 B12288.27;41460 B12288.28;41185 B12288.55;41490 B12288.56;41724 B12288.29;41829 B12288.30;41724 B12288.47;41829 B12288.48;41866 B12288.31;41906 B12288.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10216 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-348155) 67108864, degreeTerms% "10216 1;10220 -1;18678 -1;20436 -1;20441 -1;21258 -1;27336 -1;29269 -2;29281 -1;31847 -2;28367 -1;31698 -1;37316 -1;37571 -1;39032 -1;39855 -1;28388 -1;31716 -1;29319 -1;31877 -1;37328 -1;39045 -2;37576 -1;39861 -2;38839 -1;39087 -1;41950 -1;42007 -1;42012 -1;42048 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10220 B12288.73;18678 B12288.74;20436 B12288.75;20441 B12288.76;21258 B12288.77;27336 B12288.78;29269 B12288.79;29281 B12288.80;31847 B12288.81;28367 B12288.82;29269 B12288.83;31698 B12288.84;31847 B12288.85;37316 B12288.86;37571 B12288.87;39032 B12288.88;39855 B12288.89;28388 B12288.90;31716 B12288.91;29319 B12288.92;31877 B12288.93;37328 B12288.94;39045 B12288.95;37576 B12288.96;39861 B12288.97;38839 B12288.98;39045 B12288.99;39087 B12288.100;39861 B12288.101;41950 B12288.102;42007 B12288.103;42012 B12288.104;42048 B12288.105"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10216 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-348155) 67108864, degreeTerms% "10216 1;10220 -1;18678 -1;20436 -1;20441 -1;21258 -1;28367 -1;29269 -2;31698 -1;31847 -2;27336 -1;29281 -1;37316 -1;37571 -1;39032 -1;39855 -1;28388 -1;31716 -1;29319 -1;31877 -1;38839 -1;39045 -2;39087 -1;39861 -2;37328 -1;37576 -1;41950 -1;42007 -1;42012 -1;42048 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10220 B12288.73;18678 B12288.74;20436 B12288.75;20441 B12288.76;21258 B12288.77;27336 B12288.78;29269 B12288.79;29281 B12288.80;31847 B12288.81;28367 B12288.82;29269 B12288.83;31698 B12288.84;31847 B12288.85;37316 B12288.86;37571 B12288.87;39032 B12288.88;39855 B12288.89;28388 B12288.90;31716 B12288.91;29319 B12288.92;31877 B12288.93;37328 B12288.94;39045 B12288.95;37576 B12288.96;39861 B12288.97;38839 B12288.98;39045 B12288.99;39087 B12288.100;39861 B12288.101;41950 B12288.102;42007 B12288.103;42012 B12288.104;42048 B12288.105"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10216 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-441613) 67108864, degreeTerms% "10216 1;10219 -1;18700 -1;20441 -2;21258 -1;28412 -2;29281 -2;31698 -2;31847 -2;38832 -1;39032 -2;39855 -1;27361 -1;29319 -2;31877 -1;37366 -2;37576 -2;39087 -2;39861 -2;41966 -1;42012 -2;42048 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10219 B12288.106;18700 B12288.107;20441 B12288.76;20441 B12288.108;21258 B12288.77;28412 B12288.109;29281 B12288.80;31698 B12288.110;31847 B12288.81;28412 B12288.111;31698 B12288.84;29281 B12288.112;31847 B12288.85;38832 B12288.113;39032 B12288.88;39032 B12288.114;39855 B12288.89;27361 B12288.115;29319 B12288.92;29319 B12288.116;31877 B12288.93;37366 B12288.117;37576 B12288.96;39087 B12288.118;39861 B12288.97;37366 B12288.119;39087 B12288.100;37576 B12288.120;39861 B12288.101;41966 B12288.121;42012 B12288.104;42012 B12288.122;42048 B12288.105"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10216 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-302791) 67108864, degreeTerms% "10216 1;10218 -1;26443 -1;27336 -1;28367 -1;29269 -1;28412 -1;29281 -1;31698 -1;31847 -1;37055 -1;37316 -2;37571 -1;38832 -1;39032 -2;39855 -1;37071 -1;37328 -1;38839 -1;39045 -1;37366 -1;37576 -1;39087 -1;39861 -1;41914 -1;41950 -2;42007 -1;41966 -1;42012 -2;42048 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10218 B12288.73;26443 B12288.123;27336 B12288.78;28367 B12288.124;29269 B12288.79;28412 B12288.109;29281 B12288.80;31698 B12288.110;31847 B12288.81;37055 B12288.125;37316 B12288.86;37316 B12288.126;37571 B12288.87;38832 B12288.113;39032 B12288.88;39032 B12288.114;39855 B12288.89;37071 B12288.127;37328 B12288.94;38839 B12288.128;39045 B12288.95;37366 B12288.117;37576 B12288.96;39087 B12288.118;39861 B12288.97;41914 B12288.129;41950 B12288.102;41950 B12288.130;42007 B12288.103;41966 B12288.121;42012 B12288.104;42012 B12288.122;42048 B12288.105"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10216 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-302791) 67108864, degreeTerms% "10216 1;10218 -1;26443 -1;28367 -1;27336 -1;29269 -1;28412 -1;31698 -1;29281 -1;31847 -1;37055 -1;37316 -2;37571 -1;38832 -1;39032 -2;39855 -1;37071 -1;38839 -1;37328 -1;39045 -1;37366 -1;39087 -1;37576 -1;39861 -1;41914 -1;41950 -2;42007 -1;41966 -1;42012 -2;42048 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10218 B12288.73;26443 B12288.123;27336 B12288.78;28367 B12288.124;29269 B12288.79;28412 B12288.109;29281 B12288.80;31698 B12288.110;31847 B12288.81;37055 B12288.125;37316 B12288.86;37316 B12288.126;37571 B12288.87;38832 B12288.113;39032 B12288.88;39032 B12288.114;39855 B12288.89;37071 B12288.127;37328 B12288.94;38839 B12288.128;39045 B12288.95;37366 B12288.117;37576 B12288.96;39087 B12288.118;39861 B12288.97;41914 B12288.129;41950 B12288.102;41950 B12288.130;42007 B12288.103;41966 B12288.121;42012 B12288.104;42012 B12288.122;42048 B12288.105"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10216 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3377) 524288, degreeTerms% "10216 1;10217 -1;26455 -1;28388 -2;31716 -1;27361 -1;29319 -2;31877 -1;37071 -2;37328 -2;38839 -2;39045 -2;37366 -2;37576 -2;39087 -2;39861 -2;41914 -1;41950 -2;42007 -1;41966 -1;42012 -2;42048 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10217 B12288.106;26455 B12288.131;28388 B12288.90;28388 B12288.132;31716 B12288.91;27361 B12288.115;29319 B12288.92;29319 B12288.116;31877 B12288.93;37071 B12288.127;37328 B12288.94;38839 B12288.128;39045 B12288.95;37366 B12288.117;37576 B12288.96;39087 B12288.118;39861 B12288.97;37071 B12288.133;38839 B12288.98;37328 B12288.134;39045 B12288.99;37366 B12288.119;39087 B12288.100;37576 B12288.120;39861 B12288.101;41914 B12288.129;41950 B12288.102;41950 B12288.130;42007 B12288.103;41966 B12288.121;42012 B12288.104;42012 B12288.122;42048 B12288.105"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10221 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-699657) 33554432, degreeTerms% "10221 1;10225 -1;18679 -1;20437 -2;21259 -1;27337 -1;29270 -2;31848 -1;28369 -2;29274 -2;31702 -2;31852 -2;37317 -2;37572 -2;39033 -2;39856 -2;38842 -1;39049 -2;39865 -1;41951 -1;42008 -2;42049 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10225 B12288.135;18679 B12288.74;20437 B12288.75;20437 B12288.76;21259 B12288.77;27337 B12288.78;29270 B12288.79;29270 B12288.80;31848 B12288.81;28369 B12288.82;29274 B12288.83;31702 B12288.84;31852 B12288.85;37317 B12288.86;37572 B12288.87;39033 B12288.88;39856 B12288.89;28369 B12288.90;31702 B12288.91;29274 B12288.92;31852 B12288.93;37317 B12288.94;39033 B12288.95;37572 B12288.96;39856 B12288.97;38842 B12288.98;39049 B12288.99;39049 B12288.100;39865 B12288.101;41951 B12288.102;42008 B12288.103;42008 B12288.104;42049 B12288.105"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10221 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-30179) 8388608, degreeTerms% "10221 1;10224 -1;18683 -1;20437 -1;20444 -1;21259 -1;28372 -1;29270 -1;31699 -1;31848 -1;27341 -1;29274 -1;29285 -2;31852 -2;37321 -1;37572 -1;39037 -2;39856 -2;28391 -1;31702 -1;38833 -1;39033 -1;37332 -1;39049 -1;37580 -1;39865 -1;41954 -1;42008 -1;42015 -1;42049 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10224 B12288.135;18683 B12288.136;20437 B12288.75;20444 B12288.108;21259 B12288.77;28372 B12288.124;29270 B12288.79;31699 B12288.110;31848 B12288.81;27341 B12288.137;29274 B12288.83;29285 B12288.112;31852 B12288.85;37321 B12288.126;37572 B12288.87;39037 B12288.114;39856 B12288.89;28391 B12288.132;31702 B12288.91;29285 B12288.116;31852 B12288.93;38833 B12288.128;39033 B12288.95;39037 B12288.118;39856 B12288.97;37332 B12288.134;39049 B12288.99;37580 B12288.120;39865 B12288.101;41954 B12288.130;42008 B12288.103;42015 B12288.122;42049 B12288.105"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10221 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-30179) 8388608, degreeTerms% "10221 1;10224 -1;18683 -1;20437 -1;20444 -1;21259 -1;28372 -1;29270 -1;31699 -1;31848 -1;28391 -1;31702 -1;29285 -2;31852 -2;38833 -1;39033 -1;39037 -2;39856 -2;27341 -1;29274 -1;37321 -1;37572 -1;37332 -1;39049 -1;37580 -1;39865 -1;41954 -1;42008 -1;42015 -1;42049 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10224 B12288.135;18683 B12288.136;20437 B12288.75;20444 B12288.108;21259 B12288.77;28372 B12288.124;29270 B12288.79;31699 B12288.110;31848 B12288.81;27341 B12288.137;29274 B12288.83;29285 B12288.112;31852 B12288.85;37321 B12288.126;37572 B12288.87;39037 B12288.114;39856 B12288.89;28391 B12288.132;31702 B12288.91;29285 B12288.116;31852 B12288.93;38833 B12288.128;39033 B12288.95;39037 B12288.118;39856 B12288.97;37332 B12288.134;39049 B12288.99;37580 B12288.120;39865 B12288.101;41954 B12288.130;42008 B12288.103;42015 B12288.122;42049 B12288.105"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10221 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2228975) 67108864, degreeTerms% "10221 1;10223 -1;26444 -1;27337 -1;28372 -2;29270 -2;31699 -1;31848 -1;37057 -2;37317 -2;37321 -2;37572 -2;38833 -2;39033 -2;39037 -2;39856 -2;41915 -1;41951 -1;41954 -2;42008 -2;42015 -1;42049 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10223 B12288.135;26444 B12288.123;27337 B12288.78;28372 B12288.124;29270 B12288.79;28372 B12288.109;29270 B12288.80;31699 B12288.110;31848 B12288.81;37057 B12288.125;37317 B12288.86;37321 B12288.126;37572 B12288.87;38833 B12288.113;39033 B12288.88;39037 B12288.114;39856 B12288.89;37057 B12288.127;37317 B12288.94;38833 B12288.128;39033 B12288.95;37321 B12288.117;37572 B12288.96;39037 B12288.118;39856 B12288.97;41915 B12288.129;41951 B12288.102;41954 B12288.130;42008 B12288.103;41954 B12288.121;42008 B12288.104;42015 B12288.122;42049 B12288.105"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10221 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-286189) 67108864, degreeTerms% "10221 1;10222 -1;26447 -1;28369 -1;27341 -1;29274 -1;28391 -1;31702 -1;29285 -1;31852 -1;37057 -1;37317 -1;37321 -1;37572 -1;38833 -1;39033 -1;39037 -1;39856 -1;37073 -1;38842 -1;37332 -2;39049 -2;37580 -1;39865 -1;41915 -1;41951 -1;41954 -2;42008 -2;42015 -1;42049 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10222 B12288.135;26447 B12288.138;28369 B12288.82;27341 B12288.137;29274 B12288.83;28391 B12288.111;31702 B12288.84;29285 B12288.112;31852 B12288.85;37057 B12288.125;37317 B12288.86;37321 B12288.126;37572 B12288.87;38833 B12288.113;39033 B12288.88;39037 B12288.114;39856 B12288.89;37073 B12288.133;38842 B12288.98;37332 B12288.134;39049 B12288.99;37332 B12288.119;39049 B12288.100;37580 B12288.120;39865 B12288.101;41915 B12288.129;41951 B12288.102;41954 B12288.130;42008 B12288.103;41954 B12288.121;42008 B12288.104;42015 B12288.122;42049 B12288.105"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10221 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-286189) 67108864, degreeTerms% "10221 1;10222 -1;26447 -1;28369 -1;28391 -1;31702 -1;27341 -1;29274 -1;29285 -1;31852 -1;37057 -1;37317 -1;38833 -1;39033 -1;37321 -1;37572 -1;39037 -1;39856 -1;37073 -1;38842 -1;37332 -2;39049 -2;37580 -1;39865 -1;41915 -1;41951 -1;41954 -2;42008 -2;42015 -1;42049 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10222 B12288.135;26447 B12288.138;28369 B12288.82;27341 B12288.137;29274 B12288.83;28391 B12288.111;31702 B12288.84;29285 B12288.112;31852 B12288.85;37057 B12288.125;37317 B12288.86;37321 B12288.126;37572 B12288.87;38833 B12288.113;39033 B12288.88;39037 B12288.114;39856 B12288.89;37073 B12288.133;38842 B12288.98;37332 B12288.134;39049 B12288.99;37332 B12288.119;39049 B12288.100;37580 B12288.120;39865 B12288.101;41915 B12288.129;41951 B12288.102;41954 B12288.130;42008 B12288.103;41954 B12288.121;42008 B12288.104;42015 B12288.122;42049 B12288.105"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10226 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-12763) 4194304, degreeTerms% "10226 1;10232 -1;18680 -1;20438 -1;20443 -1;21261 -1;27339 -1;29272 -1;29284 -1;31850 -1;28368 -1;29275 -1;31703 -1;31854 -1;37319 -1;37573 -1;39035 -1;39857 -1;28390 -1;31718 -1;29322 -1;31880 -1;37331 -1;39048 -1;37579 -1;39864 -1;38846 -1;39053 -1;39092 -1;39870 -1;41952 -1;42009 -1;42014 -1;42050 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10232 B12288.106;18680 B12288.74;20438 B12288.75;20443 B12288.76;21261 B12288.77;27339 B12288.78;29272 B12288.79;29284 B12288.80;31850 B12288.81;28368 B12288.82;29275 B12288.83;31703 B12288.84;31854 B12288.85;37319 B12288.86;37573 B12288.87;39035 B12288.88;39857 B12288.89;28390 B12288.90;31718 B12288.91;29322 B12288.92;31880 B12288.93;37331 B12288.94;39048 B12288.95;37579 B12288.96;39864 B12288.97;38846 B12288.98;39053 B12288.99;39092 B12288.100;39870 B12288.101;41952 B12288.102;42009 B12288.103;42014 B12288.104;42050 B12288.105"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10226 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-910615) 67108864, degreeTerms% "10226 1;10231 -1;18684 -1;20438 -1;20447 -1;21261 -1;28373 -1;29272 -1;31700 -1;31850 -1;27342 -1;29275 -1;29289 -1;31854 -1;37322 -1;37573 -1;39038 -1;39857 -1;28396 -1;31718 -1;29324 -1;31880 -1;38841 -1;39048 -1;39089 -1;39864 -1;37335 -1;39053 -1;37584 -1;39870 -1;41955 -1;42009 -1;42018 -1;42050 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10231 B12288.106;18684 B12288.136;20438 B12288.75;20447 B12288.108;21261 B12288.77;28373 B12288.124;29272 B12288.79;31700 B12288.110;31850 B12288.81;27342 B12288.137;29275 B12288.83;29289 B12288.112;31854 B12288.85;37322 B12288.126;37573 B12288.87;39038 B12288.114;39857 B12288.89;28396 B12288.132;31718 B12288.91;29324 B12288.116;31880 B12288.93;38841 B12288.128;39048 B12288.95;39089 B12288.118;39864 B12288.97;37335 B12288.134;39053 B12288.99;37584 B12288.120;39870 B12288.101;41955 B12288.130;42009 B12288.103;42018 B12288.122;42050 B12288.105"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10226 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-67673) 16777216, degreeTerms% "10226 1;10230 -1;18702 -1;20443 -1;20447 -1;21261 -1;28414 -1;29284 -1;31700 -1;31850 -1;28415 -1;31703 -1;29289 -1;31854 -1;38834 -1;39035 -1;39038 -1;39857 -1;27363 -1;29322 -1;29324 -1;31880 -1;37368 -1;37579 -1;39089 -1;39864 -1;37370 -1;39092 -1;37584 -1;39870 -1;41968 -1;42014 -1;42018 -1;42050 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10230 B12288.106;18702 B12288.107;20443 B12288.76;20447 B12288.108;21261 B12288.77;28414 B12288.109;29284 B12288.80;31700 B12288.110;31850 B12288.81;28415 B12288.111;31703 B12288.84;29289 B12288.112;31854 B12288.85;38834 B12288.113;39035 B12288.88;39038 B12288.114;39857 B12288.89;27363 B12288.115;29322 B12288.92;29324 B12288.116;31880 B12288.93;37368 B12288.117;37579 B12288.96;39089 B12288.118;39864 B12288.97;37370 B12288.119;39092 B12288.100;37584 B12288.120;39870 B12288.101;41968 B12288.121;42014 B12288.104;42018 B12288.122;42050 B12288.105"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12304
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12320

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10226 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-254673) 33554432, degreeTerms% "10226 1;10229 -1;26445 -1;27339 -1;28373 -1;29272 -1;28414 -1;29284 -1;31700 -1;31850 -1;37056 -1;37319 -1;37322 -1;37573 -1;38834 -1;39035 -1;39038 -1;39857 -1;37072 -1;37331 -1;38841 -1;39048 -1;37368 -1;37579 -1;39089 -1;39864 -1;41916 -1;41952 -1;41955 -1;42009 -1;41968 -1;42014 -1;42018 -1;42050 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10229 B12288.106;26445 B12288.123;27339 B12288.78;28373 B12288.124;29272 B12288.79;28414 B12288.109;29284 B12288.80;31700 B12288.110;31850 B12288.81;37056 B12288.125;37319 B12288.86;37322 B12288.126;37573 B12288.87;38834 B12288.113;39035 B12288.88;39038 B12288.114;39857 B12288.89;37072 B12288.127;37331 B12288.94;38841 B12288.128;39048 B12288.95;37368 B12288.117;37579 B12288.96;39089 B12288.118;39864 B12288.97;41916 B12288.129;41952 B12288.102;41955 B12288.130;42009 B12288.103;41968 B12288.121;42014 B12288.104;42018 B12288.122;42050 B12288.105"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10226 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-191183) 33554432, degreeTerms% "10226 1;10228 -1;26431 -1;28368 -1;27342 -1;29275 -1;28415 -1;31703 -1;29289 -1;31854 -1;37056 -1;37319 -1;37322 -1;37573 -1;38834 -1;39035 -1;39038 -1;39857 -1;37075 -1;38846 -1;37335 -1;39053 -1;37370 -1;39092 -1;37584 -1;39870 -1;41916 -1;41952 -1;41955 -1;42009 -1;41968 -1;42014 -1;42018 -1;42050 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10228 B12288.106;26431 B12288.138;28368 B12288.82;27342 B12288.137;29275 B12288.83;28415 B12288.111;31703 B12288.84;29289 B12288.112;31854 B12288.85;37056 B12288.125;37319 B12288.86;37322 B12288.126;37573 B12288.87;38834 B12288.113;39035 B12288.88;39038 B12288.114;39857 B12288.89;37075 B12288.133;38846 B12288.98;37335 B12288.134;39053 B12288.99;37370 B12288.119;39092 B12288.100;37584 B12288.120;39870 B12288.101;41916 B12288.129;41952 B12288.102;41955 B12288.130;42009 B12288.103;41968 B12288.121;42014 B12288.104;42018 B12288.122;42050 B12288.105"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10226 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-158769) 33554432, degreeTerms% "10226 1;10227 -1;26456 -1;28390 -1;28396 -1;31718 -1;27363 -1;29322 -1;29324 -1;31880 -1;37072 -1;37331 -1;38841 -1;39048 -1;37368 -1;37579 -1;39089 -1;39864 -1;37075 -1;38846 -1;37335 -1;39053 -1;37370 -1;39092 -1;37584 -1;39870 -1;41916 -1;41952 -1;41955 -1;42009 -1;41968 -1;42014 -1;42018 -1;42050 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10227 B12288.106;26456 B12288.131;28390 B12288.90;28396 B12288.132;31718 B12288.91;27363 B12288.115;29322 B12288.92;29324 B12288.116;31880 B12288.93;37072 B12288.127;37331 B12288.94;38841 B12288.128;39048 B12288.95;37368 B12288.117;37579 B12288.96;39089 B12288.118;39864 B12288.97;37075 B12288.133;38846 B12288.98;37335 B12288.134;39053 B12288.99;37370 B12288.119;39092 B12288.100;37584 B12288.120;39870 B12288.101;41916 B12288.129;41952 B12288.102;41955 B12288.130;42009 B12288.103;41968 B12288.121;42014 B12288.104;42018 B12288.122;42050 B12288.105"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10233 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1455481) 67108864, degreeTerms% "10233 1;10239 -1;18681 -1;20439 -1;20442 -1;21262 -1;27340 -1;29273 -1;29283 -1;31851 -1;28371 -1;29277 -1;31704 -1;31855 -1;37320 -1;37574 -1;39036 -1;39858 -1;28379 -1;31717 -1;29320 -1;31879 -1;37330 -1;39047 -1;37578 -1;39863 -1;38847 -1;39054 -1;39091 -1;39871 -1;41953 -1;42010 -1;42013 -1;42051 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10239 B12288.106;18681 B12288.74;20439 B12288.75;20442 B12288.76;21262 B12288.77;27340 B12288.78;29273 B12288.79;29283 B12288.80;31851 B12288.81;28371 B12288.82;29277 B12288.83;31704 B12288.84;31855 B12288.85;37320 B12288.86;37574 B12288.87;39036 B12288.88;39858 B12288.89;28379 B12288.90;31717 B12288.91;29320 B12288.92;31879 B12288.93;37330 B12288.94;39047 B12288.95;37578 B12288.96;39863 B12288.97;38847 B12288.98;39054 B12288.99;39091 B12288.100;39871 B12288.101;41953 B12288.102;42010 B12288.103;42013 B12288.104;42051 B12288.105"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10233 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-953741) 67108864, degreeTerms% "10233 1;10238 -1;18685 -1;20439 -1;20448 -1;21262 -1;28374 -1;29273 -1;31701 -1;31851 -1;27343 -1;29277 -1;29290 -1;31855 -1;37323 -1;37574 -1;39039 -1;39858 -1;28394 -1;31717 -1;29323 -1;31879 -1;38840 -1;39047 -1;39088 -1;39863 -1;37336 -1;39054 -1;37585 -1;39871 -1;41956 -1;42010 -1;42019 -1;42051 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10238 B12288.106;18685 B12288.136;20439 B12288.75;20448 B12288.108;21262 B12288.77;28374 B12288.124;29273 B12288.79;31701 B12288.110;31851 B12288.81;27343 B12288.137;29277 B12288.83;29290 B12288.112;31855 B12288.85;37323 B12288.126;37574 B12288.87;39039 B12288.114;39858 B12288.89;28394 B12288.132;31717 B12288.91;29323 B12288.116;31879 B12288.93;38840 B12288.128;39047 B12288.95;39088 B12288.118;39863 B12288.97;37336 B12288.134;39054 B12288.99;37585 B12288.120;39871 B12288.101;41956 B12288.130;42010 B12288.103;42019 B12288.122;42051 B12288.105"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10233 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-68647) 4194304, degreeTerms% "10233 1;10237 -1;18701 -1;20442 -1;20448 -1;21262 -1;28413 -1;29283 -1;31701 -1;31851 -1;28417 -1;31704 -1;29290 -1;31855 -1;38835 -1;39036 -1;39039 -1;39858 -1;27362 -1;29320 -1;29323 -1;31879 -1;37367 -1;37578 -1;39088 -1;39863 -1;37369 -1;39091 -1;37585 -1;39871 -1;41967 -1;42013 -1;42019 -1;42051 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10237 B12288.106;18701 B12288.107;20442 B12288.76;20448 B12288.108;21262 B12288.77;28413 B12288.109;29283 B12288.80;31701 B12288.110;31851 B12288.81;28417 B12288.111;31704 B12288.84;29290 B12288.112;31855 B12288.85;38835 B12288.113;39036 B12288.88;39039 B12288.114;39858 B12288.89;27362 B12288.115;29320 B12288.92;29323 B12288.116;31879 B12288.93;37367 B12288.117;37578 B12288.96;39088 B12288.118;39863 B12288.97;37369 B12288.119;39091 B12288.100;37585 B12288.120;39871 B12288.101;41967 B12288.121;42013 B12288.104;42019 B12288.122;42051 B12288.105"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10233 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2063207) 67108864, degreeTerms% "10233 1;10236 -1;26446 -1;27340 -1;28374 -1;29273 -1;28413 -1;29283 -1;31701 -1;31851 -1;37058 -1;37320 -1;37323 -1;37574 -1;38835 -1;39036 -1;39039 -1;39858 -1;37062 -1;37330 -1;38840 -1;39047 -1;37367 -1;37578 -1;39088 -1;39863 -1;41917 -1;41953 -1;41956 -1;42010 -1;41967 -1;42013 -1;42019 -1;42051 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10236 B12288.106;26446 B12288.123;27340 B12288.78;28374 B12288.124;29273 B12288.79;28413 B12288.109;29283 B12288.80;31701 B12288.110;31851 B12288.81;37058 B12288.125;37320 B12288.86;37323 B12288.126;37574 B12288.87;38835 B12288.113;39036 B12288.88;39039 B12288.114;39858 B12288.89;37062 B12288.127;37330 B12288.94;38840 B12288.128;39047 B12288.95;37367 B12288.117;37578 B12288.96;39088 B12288.118;39863 B12288.97;41917 B12288.129;41953 B12288.102;41956 B12288.130;42010 B12288.103;41967 B12288.121;42013 B12288.104;42019 B12288.122;42051 B12288.105"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10233 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-63445) 8388608, degreeTerms% "10233 1;10235 -1;26448 -1;28371 -1;27343 -1;29277 -1;28417 -1;31704 -1;29290 -1;31855 -1;37058 -1;37320 -1;37323 -1;37574 -1;38835 -1;39036 -1;39039 -1;39858 -1;37077 -1;38847 -1;37336 -1;39054 -1;37369 -1;39091 -1;37585 -1;39871 -1;41917 -1;41953 -1;41956 -1;42010 -1;41967 -1;42013 -1;42019 -1;42051 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10235 B12288.106;26448 B12288.138;28371 B12288.82;27343 B12288.137;29277 B12288.83;28417 B12288.111;31704 B12288.84;29290 B12288.112;31855 B12288.85;37058 B12288.125;37320 B12288.86;37323 B12288.126;37574 B12288.87;38835 B12288.113;39036 B12288.88;39039 B12288.114;39858 B12288.89;37077 B12288.133;38847 B12288.98;37336 B12288.134;39054 B12288.99;37369 B12288.119;39091 B12288.100;37585 B12288.120;39871 B12288.101;41917 B12288.129;41953 B12288.102;41956 B12288.130;42010 B12288.103;41967 B12288.121;42013 B12288.104;42019 B12288.122;42051 B12288.105"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10233 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-513717) 67108864, degreeTerms% "10233 1;10234 -1;26435 -1;28379 -1;28394 -1;31717 -1;27362 -1;29320 -1;29323 -1;31879 -1;37062 -1;37330 -1;38840 -1;39047 -1;37367 -1;37578 -1;39088 -1;39863 -1;37077 -1;38847 -1;37336 -1;39054 -1;37369 -1;39091 -1;37585 -1;39871 -1;41917 -1;41953 -1;41956 -1;42010 -1;41967 -1;42013 -1;42019 -1;42051 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10234 B12288.106;26435 B12288.131;28379 B12288.90;28394 B12288.132;31717 B12288.91;27362 B12288.115;29320 B12288.92;29323 B12288.116;31879 B12288.93;37062 B12288.127;37330 B12288.94;38840 B12288.128;39047 B12288.95;37367 B12288.117;37578 B12288.96;39088 B12288.118;39863 B12288.97;37077 B12288.133;38847 B12288.98;37336 B12288.134;39054 B12288.99;37369 B12288.119;39091 B12288.100;37585 B12288.120;39871 B12288.101;41917 B12288.129;41953 B12288.102;41956 B12288.130;42010 B12288.103;41967 B12288.121;42013 B12288.104;42019 B12288.122;42051 B12288.105"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10240 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-852417) 67108864, degreeTerms% "10240 1;10246 -1;18686 -1;20440 -1;20445 -1;21264 -1;27344 -1;29278 -1;29286 -1;31857 -1;28377 -1;29279 -1;31706 -1;31858 -1;37324 -1;37575 -1;39041 -1;39860 -1;28392 -1;31710 -1;29304 -1;31869 -1;37333 -1;39050 -1;37582 -1;39867 -1;38844 -1;39051 -1;39079 -1;39868 -1;41957 -1;42011 -1;42016 -1;42052 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10246 B12288.106;18686 B12288.74;20440 B12288.75;20445 B12288.76;21264 B12288.77;27344 B12288.78;29278 B12288.79;29286 B12288.80;31857 B12288.81;28377 B12288.82;29279 B12288.83;31706 B12288.84;31858 B12288.85;37324 B12288.86;37575 B12288.87;39041 B12288.88;39860 B12288.89;28392 B12288.90;31710 B12288.91;29304 B12288.92;31869 B12288.93;37333 B12288.94;39050 B12288.95;37582 B12288.96;39867 B12288.97;38844 B12288.98;39051 B12288.99;39079 B12288.100;39868 B12288.101;41957 B12288.102;42011 B12288.103;42016 B12288.104;42052 B12288.105"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10240 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-61435) 8388608, degreeTerms% "10240 1;10245 -1;18687 -1;20440 -1;20446 -1;21264 -1;28375 -1;29278 -1;31705 -1;31857 -1;27345 -1;29279 -1;29288 -1;31858 -1;37325 -1;37575 -1;39042 -1;39860 -1;28393 -1;31710 -1;29312 -1;31869 -1;38843 -1;39050 -1;39070 -1;39867 -1;37334 -1;39051 -1;37583 -1;39868 -1;41958 -1;42011 -1;42017 -1;42052 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10245 B12288.106;18687 B12288.136;20440 B12288.75;20446 B12288.108;21264 B12288.77;28375 B12288.124;29278 B12288.79;31705 B12288.110;31857 B12288.81;27345 B12288.137;29279 B12288.83;29288 B12288.112;31858 B12288.85;37325 B12288.126;37575 B12288.87;39042 B12288.114;39860 B12288.89;28393 B12288.132;31710 B12288.91;29312 B12288.116;31869 B12288.93;38843 B12288.128;39050 B12288.95;39070 B12288.118;39867 B12288.97;37334 B12288.134;39051 B12288.99;37583 B12288.120;39868 B12288.101;41958 B12288.130;42011 B12288.103;42017 B12288.122;42052 B12288.105"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10240 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-650381) 67108864, degreeTerms% "10240 1;10244 -1;18691 -1;20445 -1;20446 -1;21264 -1;28382 -1;29286 -1;31705 -1;31857 -1;28406 -1;31706 -1;29288 -1;31858 -1;38837 -1;39041 -1;39042 -1;39860 -1;27355 -1;29304 -1;29312 -1;31869 -1;37351 -1;37582 -1;39070 -1;39867 -1;37359 -1;39079 -1;37583 -1;39868 -1;41961 -1;42016 -1;42017 -1;42052 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10244 B12288.106;18691 B12288.107;20445 B12288.76;20446 B12288.108;21264 B12288.77;28382 B12288.109;29286 B12288.80;31705 B12288.110;31857 B12288.81;28406 B12288.111;31706 B12288.84;29288 B12288.112;31858 B12288.85;38837 B12288.113;39041 B12288.88;39042 B12288.114;39860 B12288.89;27355 B12288.115;29304 B12288.92;29312 B12288.116;31869 B12288.93;37351 B12288.117;37582 B12288.96;39070 B12288.118;39867 B12288.97;37359 B12288.119;39079 B12288.100;37583 B12288.120;39868 B12288.101;41961 B12288.121;42016 B12288.104;42017 B12288.122;42052 B12288.105"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10240 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-37967) 67108864, degreeTerms% "10240 1;10243 -1;26432 -1;27344 -1;28375 -1;29278 -1;28382 -1;29286 -1;31705 -1;31857 -1;37059 -1;37324 -1;37325 -1;37575 -1;38837 -1;39041 -1;39042 -1;39860 -1;37065 -1;37333 -1;38843 -1;39050 -1;37351 -1;37582 -1;39070 -1;39867 -1;41918 -1;41957 -1;41958 -1;42011 -1;41961 -1;42016 -1;42017 -1;42052 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10243 B12288.106;26432 B12288.139;27344 B12288.78;28375 B12288.124;29278 B12288.79;28382 B12288.109;29286 B12288.80;31705 B12288.110;31857 B12288.81;37059 B12288.125;37324 B12288.86;37325 B12288.126;37575 B12288.87;38837 B12288.113;39041 B12288.88;39042 B12288.114;39860 B12288.89;37065 B12288.140;37333 B12288.94;38843 B12288.128;39050 B12288.95;37351 B12288.117;37582 B12288.96;39070 B12288.118;39867 B12288.97;41918 B12288.129;41957 B12288.102;41958 B12288.130;42011 B12288.103;41961 B12288.121;42016 B12288.104;42017 B12288.122;42052 B12288.105"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10240 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-83255) 33554432, degreeTerms% "10240 1;10242 -1;26449 -1;28377 -1;27345 -1;29279 -1;28406 -1;31706 -1;29288 -1;31858 -1;37059 -1;37324 -1;37325 -1;37575 -1;38837 -1;39041 -1;39042 -1;39860 -1;37074 -1;38844 -1;37334 -1;39051 -1;37359 -1;39079 -1;37583 -1;39868 -1;41918 -1;41957 -1;41958 -1;42011 -1;41961 -1;42016 -1;42017 -1;42052 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10242 B12288.106;26449 B12288.138;28377 B12288.82;27345 B12288.137;29279 B12288.83;28406 B12288.111;31706 B12288.84;29288 B12288.112;31858 B12288.85;37059 B12288.125;37324 B12288.86;37325 B12288.126;37575 B12288.87;38837 B12288.113;39041 B12288.88;39042 B12288.114;39860 B12288.89;37074 B12288.133;38844 B12288.98;37334 B12288.134;39051 B12288.99;37359 B12288.119;39079 B12288.100;37583 B12288.120;39868 B12288.101;41918 B12288.129;41957 B12288.102;41958 B12288.130;42011 B12288.103;41961 B12288.121;42016 B12288.104;42017 B12288.122;42052 B12288.105"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10240 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (373233) 33554432, degreeTerms% "10240 1;10241 -1;26452 -1;28392 -1;28393 -1;31710 -1;27355 -1;29304 -1;29312 -1;31869 -1;37065 -1;37333 -1;38843 -1;39050 -1;37351 -1;37582 -1;39070 -1;39867 -1;37074 -1;38844 -1;37334 -1;39051 -1;37359 -1;39079 -1;37583 -1;39868 -1;41918 -1;41957 -1;41958 -1;42011 -1;41961 -1;42016 -1;42017 -1;42052 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10241 B12288.106;26452 B12288.131;28392 B12288.90;28393 B12288.132;31710 B12288.91;27355 B12288.115;29304 B12288.92;29312 B12288.116;31869 B12288.93;37065 B12288.140;37333 B12288.94;38843 B12288.128;39050 B12288.95;37351 B12288.117;37582 B12288.96;39070 B12288.118;39867 B12288.97;37074 B12288.133;38844 B12288.98;37334 B12288.134;39051 B12288.99;37359 B12288.119;39079 B12288.100;37583 B12288.120;39868 B12288.101;41918 B12288.129;41957 B12288.102;41958 B12288.130;42011 B12288.103;41961 B12288.121;42016 B12288.104;42017 B12288.122;42052 B12288.105"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10247 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-722107) 67108864, degreeTerms% "10247 1;10253 -1;18688 -1;20449 -1;20455 -1;21270 -1;27353 -1;29302 -1;29311 -1;31867 -1;28378 -1;29326 -1;31720 -1;31889 -1;37349 -1;37588 -1;39068 -1;39874 -1;28405 -1;31727 -1;29337 -1;31894 -1;37358 -1;39078 -1;37594 -1;39881 -1;38869 -1;39113 -1;39117 -1;39888 -1;41959 -1;42020 -1;42026 -1;42053 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10253 B12288.106;18688 B12288.74;20449 B12288.75;20455 B12288.76;21270 B12288.77;27353 B12288.78;29302 B12288.79;29311 B12288.80;31867 B12288.81;28378 B12288.82;29326 B12288.83;31720 B12288.84;31889 B12288.85;37349 B12288.86;37588 B12288.87;39068 B12288.88;39874 B12288.89;28405 B12288.90;31727 B12288.91;29337 B12288.92;31894 B12288.93;37358 B12288.94;39078 B12288.95;37594 B12288.96;39881 B12288.97;38869 B12288.98;39113 B12288.99;39117 B12288.100;39888 B12288.101;41959 B12288.102;42020 B12288.103;42026 B12288.104;42053 B12288.105"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12320
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12336

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10247 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-601621) 33554432, degreeTerms% "10247 1;10252 -1;18703 -1;20449 -1;20461 -1;21270 -1;28418 -1;29302 -1;31708 -1;31867 -1;27365 -1;29326 -1;29341 -1;31889 -1;37373 -1;37588 -1;39095 -1;39874 -1;28432 -1;31727 -1;29344 -1;31894 -1;38859 -1;39078 -1;39102 -1;39881 -1;37384 -1;39113 -1;37598 -1;39888 -1;41969 -1;42020 -1;42030 -1;42053 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10252 B12288.106;18703 B12288.136;20449 B12288.75;20461 B12288.108;21270 B12288.77;28418 B12288.124;29302 B12288.79;31708 B12288.110;31867 B12288.81;27365 B12288.137;29326 B12288.83;29341 B12288.112;31889 B12288.85;37373 B12288.126;37588 B12288.87;39095 B12288.114;39874 B12288.89;28432 B12288.132;31727 B12288.91;29344 B12288.116;31894 B12288.93;38859 B12288.128;39078 B12288.95;39102 B12288.118;39881 B12288.97;37384 B12288.134;39113 B12288.99;37598 B12288.120;39888 B12288.101;41969 B12288.130;42020 B12288.103;42030 B12288.122;42053 B12288.105"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10247 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-194783) 16777216, degreeTerms% "10247 1;10251 -1;18707 -1;20455 -1;20461 -1;21270 -1;28423 -1;29311 -1;31708 -1;31867 -1;28427 -1;31720 -1;29341 -1;31889 -1;38850 -1;39068 -1;39095 -1;39874 -1;27370 -1;29337 -1;29344 -1;31894 -1;37379 -1;37594 -1;39102 -1;39881 -1;37388 -1;39117 -1;37598 -1;39888 -1;41973 -1;42026 -1;42030 -1;42053 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10251 B12288.106;18707 B12288.107;20455 B12288.76;20461 B12288.108;21270 B12288.77;28423 B12288.109;29311 B12288.80;31708 B12288.110;31867 B12288.81;28427 B12288.111;31720 B12288.84;29341 B12288.112;31889 B12288.85;38850 B12288.113;39068 B12288.88;39095 B12288.114;39874 B12288.89;27370 B12288.115;29337 B12288.92;29344 B12288.116;31894 B12288.93;37379 B12288.117;37594 B12288.96;39102 B12288.118;39881 B12288.97;37388 B12288.119;39117 B12288.100;37598 B12288.120;39888 B12288.101;41973 B12288.121;42026 B12288.104;42030 B12288.122;42053 B12288.105"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10247 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-452893) 33554432, degreeTerms% "10247 1;10250 -1;26450 -1;27353 -1;28418 -1;29302 -1;28423 -1;29311 -1;31708 -1;31867 -1;37061 -1;37349 -1;37373 -1;37588 -1;38850 -1;39068 -1;39095 -1;39874 -1;37079 -1;37358 -1;38859 -1;39078 -1;37379 -1;37594 -1;39102 -1;39881 -1;41919 -1;41959 -1;41969 -1;42020 -1;41973 -1;42026 -1;42030 -1;42053 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10250 B12288.106;26450 B12288.123;27353 B12288.78;28418 B12288.124;29302 B12288.79;28423 B12288.109;29311 B12288.80;31708 B12288.110;31867 B12288.81;37061 B12288.125;37349 B12288.86;37373 B12288.126;37588 B12288.87;38850 B12288.113;39068 B12288.88;39095 B12288.114;39874 B12288.89;37079 B12288.127;37358 B12288.94;38859 B12288.128;39078 B12288.95;37379 B12288.117;37594 B12288.96;39102 B12288.118;39881 B12288.97;41919 B12288.129;41959 B12288.102;41969 B12288.130;42020 B12288.103;41973 B12288.121;42026 B12288.104;42030 B12288.122;42053 B12288.105"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10247 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-697843) 67108864, degreeTerms% "10247 1;10249 -1;26428 -1;28378 -1;27365 -1;29326 -1;28427 -1;31720 -1;29341 -1;31889 -1;37061 -1;37349 -1;37373 -1;37588 -1;38850 -1;39068 -1;39095 -1;39874 -1;37085 -1;38869 -1;37384 -1;39113 -1;37388 -1;39117 -1;37598 -1;39888 -1;41919 -1;41959 -1;41969 -1;42020 -1;41973 -1;42026 -1;42030 -1;42053 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10249 B12288.106;26428 B12288.138;28378 B12288.82;27365 B12288.137;29326 B12288.83;28427 B12288.111;31720 B12288.84;29341 B12288.112;31889 B12288.85;37061 B12288.125;37349 B12288.86;37373 B12288.126;37588 B12288.87;38850 B12288.113;39068 B12288.88;39095 B12288.114;39874 B12288.89;37085 B12288.133;38869 B12288.98;37384 B12288.134;39113 B12288.99;37388 B12288.119;39117 B12288.100;37598 B12288.120;39888 B12288.101;41919 B12288.129;41959 B12288.102;41969 B12288.130;42020 B12288.103;41973 B12288.121;42026 B12288.104;42030 B12288.122;42053 B12288.105"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10247 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-699705) 67108864, degreeTerms% "10247 1;10248 -1;26457 -1;28405 -1;28432 -1;31727 -1;27370 -1;29337 -1;29344 -1;31894 -1;37079 -1;37358 -1;38859 -1;39078 -1;37379 -1;37594 -1;39102 -1;39881 -1;37085 -1;38869 -1;37384 -1;39113 -1;37388 -1;39117 -1;37598 -1;39888 -1;41919 -1;41959 -1;41969 -1;42020 -1;41973 -1;42026 -1;42030 -1;42053 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10248 B12288.106;26457 B12288.131;28405 B12288.90;28432 B12288.132;31727 B12288.91;27370 B12288.115;29337 B12288.92;29344 B12288.116;31894 B12288.93;37079 B12288.127;37358 B12288.94;38859 B12288.128;39078 B12288.95;37379 B12288.117;37594 B12288.96;39102 B12288.118;39881 B12288.97;37085 B12288.133;38869 B12288.98;37384 B12288.134;39113 B12288.99;37388 B12288.119;39117 B12288.100;37598 B12288.120;39888 B12288.101;41919 B12288.129;41959 B12288.102;41969 B12288.130;42020 B12288.103;41973 B12288.121;42026 B12288.104;42030 B12288.122;42053 B12288.105"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10254 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2967413) 67108864, degreeTerms% "10254 1;10258 -1;18689 -1;20450 -2;21271 -1;27354 -1;29303 -2;31868 -1;28381 -2;29328 -2;31722 -2;31890 -2;37350 -2;37589 -2;39069 -2;39875 -2;38870 -1;39114 -2;39889 -1;41960 -1;42021 -2;42054 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10258 B12288.135;18689 B12288.74;20450 B12288.75;20450 B12288.76;21271 B12288.77;27354 B12288.78;29303 B12288.79;29303 B12288.80;31868 B12288.81;28381 B12288.82;29328 B12288.83;31722 B12288.84;31890 B12288.85;37350 B12288.86;37589 B12288.87;39069 B12288.88;39875 B12288.89;28381 B12288.90;31722 B12288.91;29328 B12288.92;31890 B12288.93;37350 B12288.94;39069 B12288.95;37589 B12288.96;39875 B12288.97;38870 B12288.98;39114 B12288.99;39114 B12288.100;39889 B12288.101;41960 B12288.102;42021 B12288.103;42021 B12288.104;42054 B12288.105"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10254 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (674967) 67108864, degreeTerms% "10254 1;10257 -1;18704 -1;20450 -1;20462 -1;21271 -1;28419 -1;29303 -1;31709 -1;31868 -1;27366 -1;29328 -1;29342 -2;31890 -2;37374 -1;37589 -1;39096 -2;39875 -2;28429 -1;31722 -1;38851 -1;39069 -1;37385 -1;39114 -1;37599 -1;39889 -1;41970 -1;42021 -1;42031 -1;42054 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10257 B12288.135;18704 B12288.136;20450 B12288.75;20462 B12288.108;21271 B12288.77;28419 B12288.124;29303 B12288.79;31709 B12288.110;31868 B12288.81;27366 B12288.137;29328 B12288.83;29342 B12288.112;31890 B12288.85;37374 B12288.126;37589 B12288.87;39096 B12288.114;39875 B12288.89;28429 B12288.132;31722 B12288.91;29342 B12288.116;31890 B12288.93;38851 B12288.128;39069 B12288.95;39096 B12288.118;39875 B12288.97;37385 B12288.134;39114 B12288.99;37599 B12288.120;39889 B12288.101;41970 B12288.130;42021 B12288.103;42031 B12288.122;42054 B12288.105"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10254 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (674967) 67108864, degreeTerms% "10254 1;10257 -1;18704 -1;20450 -1;20462 -1;21271 -1;28419 -1;29303 -1;31709 -1;31868 -1;28429 -1;31722 -1;29342 -2;31890 -2;38851 -1;39069 -1;39096 -2;39875 -2;27366 -1;29328 -1;37374 -1;37589 -1;37385 -1;39114 -1;37599 -1;39889 -1;41970 -1;42021 -1;42031 -1;42054 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10257 B12288.135;18704 B12288.136;20450 B12288.75;20462 B12288.108;21271 B12288.77;28419 B12288.124;29303 B12288.79;31709 B12288.110;31868 B12288.81;27366 B12288.137;29328 B12288.83;29342 B12288.112;31890 B12288.85;37374 B12288.126;37589 B12288.87;39096 B12288.114;39875 B12288.89;28429 B12288.132;31722 B12288.91;29342 B12288.116;31890 B12288.93;38851 B12288.128;39069 B12288.95;39096 B12288.118;39875 B12288.97;37385 B12288.134;39114 B12288.99;37599 B12288.120;39889 B12288.101;41970 B12288.130;42021 B12288.103;42031 B12288.122;42054 B12288.105"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10254 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-4930449) 67108864, degreeTerms% "10254 1;10256 -1;26451 -1;27354 -1;28419 -2;29303 -2;31709 -1;31868 -1;37063 -2;37350 -2;37374 -2;37589 -2;38851 -2;39069 -2;39096 -2;39875 -2;41920 -1;41960 -1;41970 -2;42021 -2;42031 -1;42054 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10256 B12288.135;26451 B12288.123;27354 B12288.78;28419 B12288.124;29303 B12288.79;28419 B12288.109;29303 B12288.80;31709 B12288.110;31868 B12288.81;37063 B12288.125;37350 B12288.86;37374 B12288.126;37589 B12288.87;38851 B12288.113;39069 B12288.88;39096 B12288.114;39875 B12288.89;37063 B12288.127;37350 B12288.94;38851 B12288.128;39069 B12288.95;37374 B12288.117;37589 B12288.96;39096 B12288.118;39875 B12288.97;41920 B12288.129;41960 B12288.102;41970 B12288.130;42021 B12288.103;41970 B12288.121;42021 B12288.104;42031 B12288.122;42054 B12288.105"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10254 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-85105) 33554432, degreeTerms% "10254 1;10255 -1;26436 -1;28381 -1;27366 -1;29328 -1;28429 -1;31722 -1;29342 -1;31890 -1;37063 -1;37350 -1;37374 -1;37589 -1;38851 -1;39069 -1;39096 -1;39875 -1;37087 -1;38870 -1;37385 -2;39114 -2;37599 -1;39889 -1;41920 -1;41960 -1;41970 -2;42021 -2;42031 -1;42054 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10255 B12288.135;26436 B12288.138;28381 B12288.82;27366 B12288.137;29328 B12288.83;28429 B12288.111;31722 B12288.84;29342 B12288.112;31890 B12288.85;37063 B12288.125;37350 B12288.86;37374 B12288.126;37589 B12288.87;38851 B12288.113;39069 B12288.88;39096 B12288.114;39875 B12288.89;37087 B12288.133;38870 B12288.98;37385 B12288.134;39114 B12288.99;37385 B12288.119;39114 B12288.100;37599 B12288.120;39889 B12288.101;41920 B12288.129;41960 B12288.102;41970 B12288.130;42021 B12288.103;41970 B12288.121;42021 B12288.104;42031 B12288.122;42054 B12288.105"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10254 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-85105) 33554432, degreeTerms% "10254 1;10255 -1;26436 -1;28381 -1;28429 -1;31722 -1;27366 -1;29328 -1;29342 -1;31890 -1;37063 -1;37350 -1;38851 -1;39069 -1;37374 -1;37589 -1;39096 -1;39875 -1;37087 -1;38870 -1;37385 -2;39114 -2;37599 -1;39889 -1;41920 -1;41960 -1;41970 -2;42021 -2;42031 -1;42054 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10255 B12288.135;26436 B12288.138;28381 B12288.82;27366 B12288.137;29328 B12288.83;28429 B12288.111;31722 B12288.84;29342 B12288.112;31890 B12288.85;37063 B12288.125;37350 B12288.86;37374 B12288.126;37589 B12288.87;38851 B12288.113;39069 B12288.88;39096 B12288.114;39875 B12288.89;37087 B12288.133;38870 B12288.98;37385 B12288.134;39114 B12288.99;37385 B12288.119;39114 B12288.100;37599 B12288.120;39889 B12288.101;41920 B12288.129;41960 B12288.102;41970 B12288.130;42021 B12288.103;41970 B12288.121;42021 B12288.104;42031 B12288.122;42054 B12288.105"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10259 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-178427) 16777216, degreeTerms% "10259 1;10263 -1;18692 -1;20451 -1;20459 -1;21272 -1;27356 -1;29305 -2;29316 -1;31871 -2;28383 -1;31711 -1;37352 -1;37590 -1;39071 -1;39876 -1;28411 -1;31728 -1;29339 -1;31895 -1;37362 -1;39083 -2;37596 -1;39884 -2;38862 -1;39105 -1;41962 -1;42022 -1;42028 -1;42055 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10263 B12288.73;18692 B12288.74;20451 B12288.75;20459 B12288.76;21272 B12288.77;27356 B12288.78;29305 B12288.79;29316 B12288.80;31871 B12288.81;28383 B12288.82;29305 B12288.83;31711 B12288.84;31871 B12288.85;37352 B12288.86;37590 B12288.87;39071 B12288.88;39876 B12288.89;28411 B12288.90;31728 B12288.91;29339 B12288.92;31895 B12288.93;37362 B12288.94;39083 B12288.95;37596 B12288.96;39884 B12288.97;38862 B12288.98;39083 B12288.99;39105 B12288.100;39884 B12288.101;41962 B12288.102;42022 B12288.103;42028 B12288.104;42055 B12288.105"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10259 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-178427) 16777216, degreeTerms% "10259 1;10263 -1;18692 -1;20451 -1;20459 -1;21272 -1;28383 -1;29305 -2;31711 -1;31871 -2;27356 -1;29316 -1;37352 -1;37590 -1;39071 -1;39876 -1;28411 -1;31728 -1;29339 -1;31895 -1;38862 -1;39083 -2;39105 -1;39884 -2;37362 -1;37596 -1;41962 -1;42022 -1;42028 -1;42055 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10263 B12288.73;18692 B12288.74;20451 B12288.75;20459 B12288.76;21272 B12288.77;27356 B12288.78;29305 B12288.79;29316 B12288.80;31871 B12288.81;28383 B12288.82;29305 B12288.83;31711 B12288.84;31871 B12288.85;37352 B12288.86;37590 B12288.87;39071 B12288.88;39876 B12288.89;28411 B12288.90;31728 B12288.91;29339 B12288.92;31895 B12288.93;37362 B12288.94;39083 B12288.95;37596 B12288.96;39884 B12288.97;38862 B12288.98;39083 B12288.99;39105 B12288.100;39884 B12288.101;41962 B12288.102;42022 B12288.103;42028 B12288.104;42055 B12288.105"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10259 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1691013) 67108864, degreeTerms% "10259 1;10262 -1;18708 -1;20459 -2;21272 -1;28424 -2;29316 -2;31711 -2;31871 -2;38852 -1;39071 -2;39876 -1;27371 -1;29339 -2;31895 -1;37381 -2;37596 -2;39105 -2;39884 -2;41974 -1;42028 -2;42055 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10262 B12288.106;18708 B12288.107;20459 B12288.76;20459 B12288.108;21272 B12288.77;28424 B12288.109;29316 B12288.80;31711 B12288.110;31871 B12288.81;28424 B12288.111;31711 B12288.84;29316 B12288.112;31871 B12288.85;38852 B12288.113;39071 B12288.88;39071 B12288.114;39876 B12288.89;27371 B12288.115;29339 B12288.92;29339 B12288.116;31895 B12288.93;37381 B12288.117;37596 B12288.96;39105 B12288.118;39884 B12288.97;37381 B12288.119;39105 B12288.100;37596 B12288.120;39884 B12288.101;41974 B12288.121;42028 B12288.104;42028 B12288.122;42055 B12288.105"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10259 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-9539) 2097152, degreeTerms% "10259 1;10261 -1;26433 -1;27356 -1;28383 -1;29305 -1;28424 -1;29316 -1;31711 -1;31871 -1;37064 -1;37352 -2;37590 -1;38852 -1;39071 -2;39876 -1;37081 -1;37362 -1;38862 -1;39083 -1;37381 -1;37596 -1;39105 -1;39884 -1;41921 -1;41962 -2;42022 -1;41974 -1;42028 -2;42055 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10261 B12288.73;26433 B12288.123;27356 B12288.78;28383 B12288.124;29305 B12288.79;28424 B12288.109;29316 B12288.80;31711 B12288.110;31871 B12288.81;37064 B12288.125;37352 B12288.86;37352 B12288.126;37590 B12288.87;38852 B12288.113;39071 B12288.88;39071 B12288.114;39876 B12288.89;37081 B12288.127;37362 B12288.94;38862 B12288.128;39083 B12288.95;37381 B12288.117;37596 B12288.96;39105 B12288.118;39884 B12288.97;41921 B12288.129;41962 B12288.102;41962 B12288.130;42022 B12288.103;41974 B12288.121;42028 B12288.104;42028 B12288.122;42055 B12288.105"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10259 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-9539) 2097152, degreeTerms% "10259 1;10261 -1;26433 -1;28383 -1;27356 -1;29305 -1;28424 -1;31711 -1;29316 -1;31871 -1;37064 -1;37352 -2;37590 -1;38852 -1;39071 -2;39876 -1;37081 -1;38862 -1;37362 -1;39083 -1;37381 -1;39105 -1;37596 -1;39884 -1;41921 -1;41962 -2;42022 -1;41974 -1;42028 -2;42055 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10261 B12288.73;26433 B12288.123;27356 B12288.78;28383 B12288.124;29305 B12288.79;28424 B12288.109;29316 B12288.80;31711 B12288.110;31871 B12288.81;37064 B12288.125;37352 B12288.86;37352 B12288.126;37590 B12288.87;38852 B12288.113;39071 B12288.88;39071 B12288.114;39876 B12288.89;37081 B12288.127;37362 B12288.94;38862 B12288.128;39083 B12288.95;37381 B12288.117;37596 B12288.96;39105 B12288.118;39884 B12288.97;41921 B12288.129;41962 B12288.102;41962 B12288.130;42022 B12288.103;41974 B12288.121;42028 B12288.104;42028 B12288.122;42055 B12288.105"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12336
end
