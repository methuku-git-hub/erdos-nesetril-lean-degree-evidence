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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01791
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
public import ENReplay.Keys.P033
public import ENReplay.Keys.P044
public import ENReplay.Keys.P049
public import ENReplay.Keys.P060
public import ENReplay.Keys.P037
public import ENReplay.Keys.P056
public import ENReplay.Keys.P058
public import ENReplay.Keys.P069
public import ENReplay.Keys.P043
public import ENReplay.Keys.P059
public import EN.Certificate.ReplayDegreeMaskMoves.Rows12480
public import ENReplay.Keys.P020

@[expose] public section

/- ENReplay.Batches.Degree.B0192 -/
section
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
end

/- ENReplay.Batches.Degree.B0193 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows12352

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10259 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (253311) 67108864, degreeTerms% "10259 1;10260 -1;26458 -1;28411 -2;31728 -1;27371 -1;29339 -2;31895 -1;37081 -2;37362 -2;38862 -2;39083 -2;37381 -2;37596 -2;39105 -2;39884 -2;41921 -1;41962 -2;42022 -1;41974 -1;42028 -2;42055 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10260 B12288.106;26458 B12288.131;28411 B12288.90;28411 B12288.132;31728 B12288.91;27371 B12288.115;29339 B12288.92;29339 B12288.116;31895 B12288.93;37081 B12288.127;37362 B12288.94;38862 B12288.128;39083 B12288.95;37381 B12288.117;37596 B12288.96;39105 B12288.118;39884 B12288.97;37081 B12288.133;38862 B12288.98;37362 B12288.134;39083 B12288.99;37381 B12288.119;39105 B12288.100;37596 B12288.120;39884 B12288.101;41921 B12288.129;41962 B12288.102;41962 B12288.130;42022 B12288.103;41974 B12288.121;42028 B12288.104;42028 B12288.122;42055 B12288.105"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10264 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-376659) 33554432, degreeTerms% "10264 1;10270 -1;18693 -1;20452 -1;20460 -1;21273 -1;27357 -1;29307 -1;29317 -1;31872 -1;28384 -1;29313 -1;31713 -1;31874 -1;37353 -1;37591 -1;39072 -1;39877 -1;28409 -1;31725 -1;29338 -1;31892 -1;37363 -1;39084 -1;37597 -1;39885 -1;38855 -1;39074 -1;39099 -1;39879 -1;41963 -1;42023 -1;42029 -1;42056 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10270 B12288.106;18693 B12288.74;20452 B12288.75;20460 B12288.76;21273 B12288.77;27357 B12288.78;29307 B12288.79;29317 B12288.80;31872 B12288.81;28384 B12288.82;29313 B12288.83;31713 B12288.141;31874 B12288.142;37353 B12288.86;37591 B12288.87;39072 B12288.88;39877 B12288.89;28409 B12288.90;31725 B12288.143;29338 B12288.92;31892 B12288.144;37363 B12288.94;39084 B12288.95;37597 B12288.96;39885 B12288.97;38855 B12288.98;39074 B12288.99;39099 B12288.100;39879 B12288.101;41963 B12288.102;42023 B12288.103;42029 B12288.104;42056 B12288.105"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10264 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1470089) 67108864, degreeTerms% "10264 1;10269 -1;18694 -1;20452 -1;20453 -1;21273 -1;28407 -1;29307 -1;31712 -1;31872 -1;27358 -1;29313 -1;29308 -1;31874 -1;37360 -1;37591 -1;39080 -1;39877 -1;28387 -1;31725 -1;29330 -1;31892 -1;38863 -1;39084 -1;39104 -1;39885 -1;37354 -1;39074 -1;37592 -1;39879 -1;41964 -1;42023 -1;42024 -1;42056 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10269 B12288.106;18694 B12288.145;20452 B12288.75;20453 B12288.108;21273 B12288.77;28407 B12288.124;29307 B12288.79;31712 B12288.110;31872 B12288.81;27358 B12288.146;29313 B12288.83;29308 B12288.112;31874 B12288.142;37360 B12288.126;37591 B12288.87;39080 B12288.114;39877 B12288.89;28387 B12288.132;31725 B12288.143;29330 B12288.116;31892 B12288.144;38863 B12288.128;39084 B12288.95;39104 B12288.118;39885 B12288.97;37354 B12288.134;39074 B12288.99;37592 B12288.120;39879 B12288.101;41964 B12288.147;42023 B12288.103;42024 B12288.122;42056 B12288.105"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10264 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2063519) 67108864, degreeTerms% "10264 1;10268 -1;18706 -1;20460 -1;20453 -1;21273 -1;28426 -1;29317 -1;31712 -1;31872 -1;28420 -1;31713 -1;29308 -1;31874 -1;38853 -1;39072 -1;39080 -1;39877 -1;27368 -1;29338 -1;29330 -1;31892 -1;37380 -1;37597 -1;39104 -1;39885 -1;37376 -1;39099 -1;37592 -1;39879 -1;41972 -1;42029 -1;42024 -1;42056 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10268 B12288.106;18706 B12288.148;20460 B12288.76;20453 B12288.108;21273 B12288.77;28426 B12288.109;29317 B12288.80;31712 B12288.110;31872 B12288.81;28420 B12288.111;31713 B12288.141;29308 B12288.112;31874 B12288.142;38853 B12288.113;39072 B12288.88;39080 B12288.114;39877 B12288.89;27368 B12288.149;29338 B12288.92;29330 B12288.116;31892 B12288.144;37380 B12288.117;37597 B12288.96;39104 B12288.118;39885 B12288.97;37376 B12288.119;39099 B12288.100;37592 B12288.120;39879 B12288.101;41972 B12288.150;42029 B12288.104;42024 B12288.122;42056 B12288.105"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10264 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-269963) 16777216, degreeTerms% "10264 1;10267 -1;26453 -1;27357 -1;28407 -1;29307 -1;28426 -1;29317 -1;31712 -1;31872 -1;37066 -1;37353 -1;37360 -1;37591 -1;38853 -1;39072 -1;39080 -1;39877 -1;37083 -1;37363 -1;38863 -1;39084 -1;37380 -1;37597 -1;39104 -1;39885 -1;41922 -1;41963 -1;41964 -1;42023 -1;41972 -1;42029 -1;42024 -1;42056 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10267 B12288.106;26453 B12288.123;27357 B12288.78;28407 B12288.124;29307 B12288.79;28426 B12288.109;29317 B12288.80;31712 B12288.110;31872 B12288.81;37066 B12288.125;37353 B12288.86;37360 B12288.126;37591 B12288.87;38853 B12288.113;39072 B12288.88;39080 B12288.114;39877 B12288.89;37083 B12288.127;37363 B12288.94;38863 B12288.128;39084 B12288.95;37380 B12288.117;37597 B12288.96;39104 B12288.118;39885 B12288.97;41922 B12288.129;41963 B12288.102;41964 B12288.147;42023 B12288.103;41972 B12288.150;42029 B12288.104;42024 B12288.122;42056 B12288.105"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10264 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2799827) 67108864, degreeTerms% "10264 1;10266 -1;26434 -1;28384 -1;27358 -1;29313 -1;28420 -1;31713 -1;29308 -1;31874 -1;37066 -1;37353 -1;37360 -1;37591 -1;38853 -1;39072 -1;39080 -1;39877 -1;37067 -1;38855 -1;37354 -1;39074 -1;37376 -1;39099 -1;37592 -1;39879 -1;41922 -1;41963 -1;41964 -1;42023 -1;41972 -1;42029 -1;42024 -1;42056 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10266 B12288.106;26434 B12288.138;28384 B12288.82;27358 B12288.146;29313 B12288.83;28420 B12288.111;31713 B12288.141;29308 B12288.112;31874 B12288.142;37066 B12288.125;37353 B12288.86;37360 B12288.126;37591 B12288.87;38853 B12288.113;39072 B12288.88;39080 B12288.114;39877 B12288.89;37067 B12288.133;38855 B12288.98;37354 B12288.134;39074 B12288.99;37376 B12288.119;39099 B12288.100;37592 B12288.120;39879 B12288.101;41922 B12288.129;41963 B12288.102;41964 B12288.147;42023 B12288.103;41972 B12288.150;42029 B12288.104;42024 B12288.122;42056 B12288.105"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10264 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-343099) 67108864, degreeTerms% "10264 1;10265 -1;26437 -1;28409 -1;28387 -1;31725 -1;27368 -1;29338 -1;29330 -1;31892 -1;37083 -1;37363 -1;38863 -1;39084 -1;37380 -1;37597 -1;39104 -1;39885 -1;37067 -1;38855 -1;37354 -1;39074 -1;37376 -1;39099 -1;37592 -1;39879 -1;41922 -1;41963 -1;41964 -1;42023 -1;41972 -1;42029 -1;42024 -1;42056 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10265 B12288.106;26437 B12288.151;28409 B12288.90;28387 B12288.132;31725 B12288.143;27368 B12288.149;29338 B12288.92;29330 B12288.116;31892 B12288.144;37083 B12288.127;37363 B12288.94;38863 B12288.128;39084 B12288.95;37380 B12288.117;37597 B12288.96;39104 B12288.118;39885 B12288.97;37067 B12288.133;38855 B12288.98;37354 B12288.134;39074 B12288.99;37376 B12288.119;39099 B12288.100;37592 B12288.120;39879 B12288.101;41922 B12288.129;41963 B12288.102;41964 B12288.147;42023 B12288.103;41972 B12288.150;42029 B12288.104;42024 B12288.122;42056 B12288.105"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10271 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (48247) 33554432, degreeTerms% "10271 1;10274 -1;18695 -1;20454 -1;20457 -1;21274 -1;27359 -1;29309 -1;29315 -2;31875 -2;28385 -1;29329 -1;31723 -1;31891 -1;37355 -1;37593 -1;39075 -2;39880 -2;28408 -1;31714 -1;37361 -1;39081 -1;37595 -1;39882 -1;38856 -1;39098 -1;41965 -1;42025 -1;42027 -1;42057 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10274 B12288.152;18695 B12288.74;20454 B12288.75;20457 B12288.76;21274 B12288.77;27359 B12288.78;29309 B12288.79;29315 B12288.80;31875 B12288.81;28385 B12288.82;29329 B12288.83;31723 B12288.84;31891 B12288.85;37355 B12288.86;37593 B12288.87;39075 B12288.88;39880 B12288.89;28408 B12288.90;31714 B12288.143;29315 B12288.92;31875 B12288.144;37361 B12288.94;39081 B12288.95;37595 B12288.96;39882 B12288.97;38856 B12288.153;39098 B12288.99;39075 B12288.100;39880 B12288.154;41965 B12288.102;42025 B12288.103;42027 B12288.104;42057 B12288.105"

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
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10271 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-45237) 2097152, degreeTerms% "10271 1;10275 -1;18705 -1;20454 -2;21274 -1;28422 -2;29309 -2;31714 -2;31875 -2;27367 -1;29329 -2;31891 -1;37375 -2;37593 -2;39098 -2;39880 -2;38860 -1;39081 -2;39882 -1;41971 -1;42025 -2;42057 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10275 B12288.152;18705 B12288.136;20454 B12288.75;20454 B12288.155;21274 B12288.77;28422 B12288.124;29309 B12288.79;31714 B12288.110;31875 B12288.81;27367 B12288.137;29329 B12288.83;29329 B12288.112;31891 B12288.85;37375 B12288.126;37593 B12288.87;39098 B12288.114;39880 B12288.89;28422 B12288.132;31714 B12288.143;29309 B12288.116;31875 B12288.144;38860 B12288.128;39081 B12288.95;39081 B12288.118;39882 B12288.97;37375 B12288.134;39098 B12288.99;37593 B12288.156;39880 B12288.154;41971 B12288.130;42025 B12288.103;42025 B12288.157;42057 B12288.105"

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
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10271 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (48247) 33554432, degreeTerms% "10271 1;10274 -1;18695 -1;20457 -1;20454 -1;21274 -1;28408 -1;29315 -2;31714 -1;31875 -2;28385 -1;31723 -1;29329 -1;31891 -1;38856 -1;39075 -2;39098 -1;39880 -2;27359 -1;29309 -1;37361 -1;37595 -1;39081 -1;39882 -1;37355 -1;37593 -1;41965 -1;42027 -1;42025 -1;42057 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10274 B12288.152;18695 B12288.74;20454 B12288.75;20457 B12288.76;21274 B12288.77;27359 B12288.78;29309 B12288.79;29315 B12288.80;31875 B12288.81;28385 B12288.82;29329 B12288.83;31723 B12288.84;31891 B12288.85;37355 B12288.86;37593 B12288.87;39075 B12288.88;39880 B12288.89;28408 B12288.90;31714 B12288.143;29315 B12288.92;31875 B12288.144;37361 B12288.94;39081 B12288.95;37595 B12288.96;39882 B12288.97;38856 B12288.153;39098 B12288.99;39075 B12288.100;39880 B12288.154;41965 B12288.102;42025 B12288.103;42027 B12288.104;42057 B12288.105"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10271 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-290693) 33554432, degreeTerms% "10271 1;10272 -1;26454 -1;27359 -1;28422 -1;29309 -1;28408 -1;29315 -1;31714 -1;31875 -1;37069 -1;37355 -1;37375 -1;37593 -1;38856 -1;39075 -1;39098 -1;39880 -1;37080 -1;37361 -2;38860 -1;39081 -2;37595 -1;39882 -1;41923 -1;41965 -2;41971 -1;42025 -2;42027 -1;42057 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10272 B12288.152;26454 B12288.123;27359 B12288.78;28422 B12288.124;29309 B12288.79;28408 B12288.109;29315 B12288.80;31714 B12288.110;31875 B12288.81;37069 B12288.125;37355 B12288.86;37375 B12288.126;37593 B12288.87;38856 B12288.113;39075 B12288.88;39098 B12288.114;39880 B12288.89;37080 B12288.127;37361 B12288.94;38860 B12288.128;39081 B12288.95;37361 B12288.117;37595 B12288.96;39081 B12288.118;39882 B12288.97;41923 B12288.129;41965 B12288.102;41971 B12288.130;42025 B12288.103;41965 B12288.150;42027 B12288.104;42025 B12288.157;42057 B12288.105"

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
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10271 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2816423) 67108864, degreeTerms% "10271 1;10273 -1;26429 -1;28385 -2;27367 -1;29329 -2;31723 -1;31891 -1;37069 -2;37355 -2;37375 -2;37593 -2;38856 -2;39075 -2;39098 -2;39880 -2;41923 -1;41965 -2;41971 -1;42025 -2;42027 -1;42057 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10273 B12288.152;26429 B12288.138;28385 B12288.82;27367 B12288.137;29329 B12288.83;28385 B12288.111;31723 B12288.84;29329 B12288.112;31891 B12288.85;37069 B12288.125;37355 B12288.86;37375 B12288.126;37593 B12288.87;38856 B12288.113;39075 B12288.88;39098 B12288.114;39880 B12288.89;37069 B12288.158;38856 B12288.153;37375 B12288.134;39098 B12288.99;37355 B12288.119;39075 B12288.100;37593 B12288.156;39880 B12288.154;41923 B12288.129;41965 B12288.102;41971 B12288.130;42025 B12288.103;41965 B12288.150;42027 B12288.104;42025 B12288.157;42057 B12288.105"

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
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10271 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-290693) 33554432, degreeTerms% "10271 1;10272 -1;26454 -1;28408 -1;28422 -1;31714 -1;27359 -1;29315 -1;29309 -1;31875 -1;37080 -1;37361 -2;38860 -1;39081 -2;37595 -1;39882 -1;37069 -1;38856 -1;37375 -1;39098 -1;37355 -1;39075 -1;37593 -1;39880 -1;41923 -1;41965 -2;41971 -1;42025 -2;42027 -1;42057 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10272 B12288.152;26454 B12288.123;27359 B12288.78;28422 B12288.124;29309 B12288.79;28408 B12288.109;29315 B12288.80;31714 B12288.110;31875 B12288.81;37069 B12288.125;37355 B12288.86;37375 B12288.126;37593 B12288.87;38856 B12288.113;39075 B12288.88;39098 B12288.114;39880 B12288.89;37080 B12288.127;37361 B12288.94;38860 B12288.128;39081 B12288.95;37361 B12288.117;37595 B12288.96;39081 B12288.118;39882 B12288.97;41923 B12288.129;41965 B12288.102;41971 B12288.130;42025 B12288.103;41965 B12288.150;42027 B12288.104;42025 B12288.157;42057 B12288.105"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10276 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-5242629) 67108864, degreeTerms% "10276 1;10280 -1;18709 -1;20463 -2;21275 -1;27302 -1;29347 -2;31898 -1;28543 -2;30008 -2;32863 -2;34049 -2;37250 -2;37614 -2;39448 -2;40017 -2;40971 -1;41209 -2;41932 -1;42064 -1;42187 -2;42313 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10280 B12288.159;18709 B12288.160;20463 B12288.161;20463 B12288.162;21275 B12288.163;27302 B12288.164;29347 B12288.165;29347 B12288.166;31898 B12288.167;28543 B12288.168;30008 B12288.169;32863 B12288.170;34049 B12288.171;37250 B12288.172;37614 B12288.173;39448 B12288.174;40017 B12288.175;28543 B12288.176;32863 B12288.177;30008 B12288.178;34049 B12288.179;37250 B12288.180;39448 B12288.181;37614 B12288.182;40017 B12288.183;40971 B12288.184;41209 B12288.185;41209 B12288.186;41932 B12288.187;42064 B12288.188;42187 B12288.189;42187 B12288.190;42313 B12288.191"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10276 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (7001) 4194304, degreeTerms% "10276 1;10279 -1;19128 -1;20463 -1;21127 -1;21275 -1;27847 -1;29347 -1;31731 -1;31898 -1;27956 -1;30008 -1;33419 -2;34049 -2;35708 -1;37614 -1;39892 -2;40017 -2;32597 -1;32863 -1;39123 -1;39448 -1;41125 -1;41209 -1;41907 -1;41932 -1;42107 -1;42187 -1;42253 -1;42313 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10279 B12288.159;19128 B12288.192;20463 B12288.161;21127 B12288.193;21275 B12288.163;27847 B12288.194;29347 B12288.165;31731 B12288.195;31898 B12288.167;27956 B12288.196;30008 B12288.169;33419 B12288.197;34049 B12288.171;35708 B12288.198;37614 B12288.173;39892 B12288.199;40017 B12288.175;32597 B12288.200;32863 B12288.177;33419 B12288.201;34049 B12288.179;39123 B12288.202;39448 B12288.181;39892 B12288.203;40017 B12288.183;41125 B12288.204;41209 B12288.185;41907 B12288.205;41932 B12288.187;42107 B12288.206;42187 B12288.189;42253 B12288.207;42313 B12288.191"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10276 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (7001) 4194304, degreeTerms% "10276 1;10279 -1;19128 -1;20463 -1;21127 -1;21275 -1;27847 -1;29347 -1;31731 -1;31898 -1;32597 -1;32863 -1;33419 -2;34049 -2;39123 -1;39448 -1;39892 -2;40017 -2;27956 -1;30008 -1;35708 -1;37614 -1;41125 -1;41209 -1;41907 -1;41932 -1;42107 -1;42187 -1;42253 -1;42313 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10279 B12288.159;19128 B12288.192;20463 B12288.161;21127 B12288.193;21275 B12288.163;27847 B12288.194;29347 B12288.165;31731 B12288.195;31898 B12288.167;27956 B12288.196;30008 B12288.169;33419 B12288.197;34049 B12288.171;35708 B12288.198;37614 B12288.173;39892 B12288.199;40017 B12288.175;32597 B12288.200;32863 B12288.177;33419 B12288.201;34049 B12288.179;39123 B12288.202;39448 B12288.181;39892 B12288.203;40017 B12288.183;41125 B12288.204;41209 B12288.185;41907 B12288.205;41932 B12288.187;42107 B12288.206;42187 B12288.189;42253 B12288.207;42313 B12288.191"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12352
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12368

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10276 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3388783) 67108864, degreeTerms% "10276 1;10278 -1;25641 -1;27302 -1;27847 -2;29347 -2;31731 -1;31898 -1;29709 -2;37250 -2;35708 -2;37614 -2;39123 -2;39448 -2;39892 -2;40017 -2;36148 -1;42064 -1;42107 -2;42187 -2;42253 -1;42313 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10278 B12288.159;25641 B12288.208;27302 B12288.164;27847 B12288.194;29347 B12288.165;27847 B12288.209;29347 B12288.166;31731 B12288.195;31898 B12288.167;29709 B12288.210;37250 B12288.172;35708 B12288.198;37614 B12288.173;39123 B12288.211;39448 B12288.174;39892 B12288.199;40017 B12288.175;29709 B12288.212;37250 B12288.180;39123 B12288.202;39448 B12288.181;35708 B12288.213;37614 B12288.182;39892 B12288.203;40017 B12288.183;36148 B12288.214;42064 B12288.188;42107 B12288.206;42187 B12288.189;42107 B12288.215;42187 B12288.190;42253 B12288.207;42313 B12288.191"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10276 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2786263) 67108864, degreeTerms% "10276 1;10277 -1;26100 -1;28543 -1;27956 -1;30008 -1;32597 -1;32863 -1;33419 -1;34049 -1;29709 -1;37250 -1;35708 -1;37614 -1;39123 -1;39448 -1;39892 -1;40017 -1;33333 -1;40971 -1;41125 -2;41209 -2;41907 -1;41932 -1;36148 -1;42064 -1;42107 -2;42187 -2;42253 -1;42313 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10277 B12288.159;26100 B12288.216;28543 B12288.168;27956 B12288.196;30008 B12288.169;32597 B12288.217;32863 B12288.170;33419 B12288.197;34049 B12288.171;29709 B12288.210;37250 B12288.172;35708 B12288.198;37614 B12288.173;39123 B12288.211;39448 B12288.174;39892 B12288.199;40017 B12288.175;33333 B12288.218;40971 B12288.184;41125 B12288.204;41209 B12288.185;41125 B12288.219;41209 B12288.186;41907 B12288.205;41932 B12288.187;36148 B12288.214;42064 B12288.188;42107 B12288.206;42187 B12288.189;42107 B12288.215;42187 B12288.190;42253 B12288.207;42313 B12288.191"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10276 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2786263) 67108864, degreeTerms% "10276 1;10277 -1;26100 -1;28543 -1;32597 -1;32863 -1;27956 -1;30008 -1;33419 -1;34049 -1;29709 -1;37250 -1;39123 -1;39448 -1;35708 -1;37614 -1;39892 -1;40017 -1;33333 -1;40971 -1;41125 -2;41209 -2;41907 -1;41932 -1;36148 -1;42064 -1;42107 -2;42187 -2;42253 -1;42313 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10277 B12288.159;26100 B12288.216;28543 B12288.168;27956 B12288.196;30008 B12288.169;32597 B12288.217;32863 B12288.170;33419 B12288.197;34049 B12288.171;29709 B12288.210;37250 B12288.172;35708 B12288.198;37614 B12288.173;39123 B12288.211;39448 B12288.174;39892 B12288.199;40017 B12288.175;33333 B12288.218;40971 B12288.184;41125 B12288.204;41209 B12288.185;41125 B12288.219;41209 B12288.186;41907 B12288.205;41932 B12288.187;36148 B12288.214;42064 B12288.188;42107 B12288.206;42187 B12288.189;42107 B12288.215;42187 B12288.190;42253 B12288.207;42313 B12288.191"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10281 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-5463413) 67108864, degreeTerms% "10281 1;10287 -1;18710 -1;20464 -1;20465 -1;21277 -1;27303 -1;29349 -1;29350 -1;31900 -1;28534 -1;29990 -1;32854 -1;34039 -1;37251 -1;37615 -1;39449 -1;40018 -1;28545 -1;32864 -1;30009 -1;34050 -1;37253 -1;39450 -1;37616 -1;40019 -1;40963 -1;41199 -1;41210 -1;41933 -1;42065 -1;42188 -1;42189 -1;42314 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10287 B12288.220;18710 B12288.160;20464 B12288.161;20465 B12288.162;21277 B12288.163;27303 B12288.164;29349 B12288.165;29350 B12288.166;31900 B12288.167;28534 B12288.168;29990 B12288.169;32854 B12288.170;34039 B12288.171;37251 B12288.172;37615 B12288.173;39449 B12288.174;40018 B12288.175;28545 B12288.176;32864 B12288.177;30009 B12288.178;34050 B12288.179;37253 B12288.180;39450 B12288.181;37616 B12288.182;40019 B12288.183;40963 B12288.184;41199 B12288.185;41210 B12288.186;41933 B12288.187;42065 B12288.188;42188 B12288.189;42189 B12288.190;42314 B12288.191"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10281 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-997421) 67108864, degreeTerms% "10281 1;10286 -1;19129 -1;20464 -1;21128 -1;21277 -1;27848 -1;29349 -1;31732 -1;31900 -1;27953 -1;29990 -1;33413 -1;34039 -1;35710 -1;37615 -1;39893 -1;40018 -1;32598 -1;32864 -1;33420 -1;34050 -1;39125 -1;39450 -1;39894 -1;40019 -1;41122 -1;41199 -1;41908 -1;41933 -1;42110 -1;42188 -1;42254 -1;42314 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10286 B12288.220;19129 B12288.192;20464 B12288.161;21128 B12288.193;21277 B12288.163;27848 B12288.194;29349 B12288.165;31732 B12288.195;31900 B12288.167;27953 B12288.196;29990 B12288.169;33413 B12288.197;34039 B12288.171;35710 B12288.198;37615 B12288.173;39893 B12288.199;40018 B12288.175;32598 B12288.200;32864 B12288.177;33420 B12288.201;34050 B12288.179;39125 B12288.202;39450 B12288.181;39894 B12288.203;40019 B12288.183;41122 B12288.204;41199 B12288.185;41908 B12288.221;41933 B12288.187;42110 B12288.206;42188 B12288.189;42254 B12288.207;42314 B12288.191"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10281 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-65997) 67108864, degreeTerms% "10281 1;10285 -1;19130 -1;20465 -1;21128 -1;21277 -1;27849 -1;29350 -1;31732 -1;31900 -1;32588 -1;32854 -1;33413 -1;34039 -1;39124 -1;39449 -1;39893 -1;40018 -1;27957 -1;30009 -1;33420 -1;34050 -1;35712 -1;37616 -1;39894 -1;40019 -1;41126 -1;41210 -1;41908 -1;41933 -1;42115 -1;42189 -1;42254 -1;42314 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10285 B12288.220;19130 B12288.222;20465 B12288.162;21128 B12288.193;21277 B12288.163;27849 B12288.209;29350 B12288.166;31732 B12288.195;31900 B12288.167;32588 B12288.217;32854 B12288.170;33413 B12288.197;34039 B12288.171;39124 B12288.211;39449 B12288.174;39893 B12288.199;40018 B12288.175;27957 B12288.223;30009 B12288.178;33420 B12288.201;34050 B12288.179;35712 B12288.213;37616 B12288.182;39894 B12288.203;40019 B12288.183;41126 B12288.224;41210 B12288.186;41908 B12288.221;41933 B12288.187;42115 B12288.215;42189 B12288.190;42254 B12288.207;42314 B12288.191"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10281 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2351549) 16777216, degreeTerms% "10281 1;10284 -1;25644 -1;27303 -1;27848 -1;29349 -1;27849 -1;29350 -1;31732 -1;31900 -1;29712 -1;37251 -1;35710 -1;37615 -1;39124 -1;39449 -1;39893 -1;40018 -1;29717 -1;37253 -1;39125 -1;39450 -1;35712 -1;37616 -1;39894 -1;40019 -1;36151 -1;42065 -1;42110 -1;42188 -1;42115 -1;42189 -1;42254 -1;42314 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10284 B12288.220;25644 B12288.208;27303 B12288.164;27848 B12288.194;29349 B12288.165;27849 B12288.209;29350 B12288.166;31732 B12288.195;31900 B12288.167;29712 B12288.210;37251 B12288.172;35710 B12288.198;37615 B12288.173;39124 B12288.211;39449 B12288.174;39893 B12288.199;40018 B12288.175;29717 B12288.212;37253 B12288.180;39125 B12288.202;39450 B12288.181;35712 B12288.213;37616 B12288.182;39894 B12288.203;40019 B12288.183;36151 B12288.214;42065 B12288.188;42110 B12288.206;42188 B12288.189;42115 B12288.215;42189 B12288.190;42254 B12288.207;42314 B12288.191"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10281 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (562173) 67108864, degreeTerms% "10281 1;10283 -1;26067 -1;28534 -1;27953 -1;29990 -1;32588 -1;32854 -1;33413 -1;34039 -1;29712 -1;37251 -1;35710 -1;37615 -1;39124 -1;39449 -1;39893 -1;40018 -1;33321 -1;40963 -1;41122 -1;41199 -1;41126 -1;41210 -1;41908 -1;41933 -1;36151 -1;42065 -1;42110 -1;42188 -1;42115 -1;42189 -1;42254 -1;42314 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10283 B12288.220;26067 B12288.216;28534 B12288.168;27953 B12288.196;29990 B12288.169;32588 B12288.217;32854 B12288.170;33413 B12288.197;34039 B12288.171;29712 B12288.210;37251 B12288.172;35710 B12288.198;37615 B12288.173;39124 B12288.211;39449 B12288.174;39893 B12288.199;40018 B12288.175;33321 B12288.218;40963 B12288.184;41122 B12288.204;41199 B12288.185;41126 B12288.224;41210 B12288.186;41908 B12288.221;41933 B12288.187;36151 B12288.214;42065 B12288.188;42110 B12288.206;42188 B12288.189;42115 B12288.215;42189 B12288.190;42254 B12288.207;42314 B12288.191"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10281 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-621979) 33554432, degreeTerms% "10281 1;10282 -1;26102 -1;28545 -1;32598 -1;32864 -1;27957 -1;30009 -1;33420 -1;34050 -1;29717 -1;37253 -1;39125 -1;39450 -1;35712 -1;37616 -1;39894 -1;40019 -1;33321 -1;40963 -1;41122 -1;41199 -1;41126 -1;41210 -1;41908 -1;41933 -1;36151 -1;42065 -1;42110 -1;42188 -1;42115 -1;42189 -1;42254 -1;42314 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10282 B12288.220;26102 B12288.225;28545 B12288.176;32598 B12288.200;32864 B12288.177;27957 B12288.223;30009 B12288.178;33420 B12288.201;34050 B12288.179;29717 B12288.212;37253 B12288.180;39125 B12288.202;39450 B12288.181;35712 B12288.213;37616 B12288.182;39894 B12288.203;40019 B12288.183;33321 B12288.218;40963 B12288.184;41122 B12288.204;41199 B12288.185;41126 B12288.224;41210 B12288.186;41908 B12288.221;41933 B12288.187;36151 B12288.214;42065 B12288.188;42110 B12288.206;42188 B12288.189;42115 B12288.215;42189 B12288.190;42254 B12288.207;42314 B12288.191"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10288 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2869173) 67108864, degreeTerms% "10288 1;10292 -1;18712 -1;20466 -2;21278 -1;27307 -1;29351 -2;31901 -1;28546 -2;29993 -2;32865 -2;34051 -2;37255 -2;37618 -2;39451 -2;40021 -2;40972 -1;41212 -2;41936 -1;42068 -1;42190 -2;42315 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10292 B12288.159;18712 B12288.160;20466 B12288.161;20466 B12288.162;21278 B12288.163;27307 B12288.164;29351 B12288.165;29351 B12288.166;31901 B12288.167;28546 B12288.168;29993 B12288.226;32865 B12288.170;34051 B12288.171;37255 B12288.172;37618 B12288.173;39451 B12288.174;40021 B12288.175;28546 B12288.176;32865 B12288.177;29993 B12288.227;34051 B12288.179;37255 B12288.180;39451 B12288.181;37618 B12288.182;40021 B12288.183;40972 B12288.184;41212 B12288.185;41212 B12288.186;41936 B12288.187;42068 B12288.188;42190 B12288.189;42190 B12288.190;42315 B12288.191"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10288 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2091061) 67108864, degreeTerms% "10288 1;10291 -1;19102 -1;20466 -1;21104 -1;21278 -1;27826 -1;29351 -1;31733 -1;31901 -1;27939 -1;29993 -1;33379 -2;34051 -2;35701 -1;37618 -1;39895 -2;40021 -2;32599 -1;32865 -1;39126 -1;39451 -1;41128 -1;41212 -1;41911 -1;41936 -1;42113 -1;42190 -1;42255 -1;42315 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10291 B12288.159;19102 B12288.192;20466 B12288.161;21104 B12288.193;21278 B12288.163;27826 B12288.194;29351 B12288.165;31733 B12288.195;31901 B12288.167;27939 B12288.196;29993 B12288.226;33379 B12288.197;34051 B12288.171;35701 B12288.198;37618 B12288.173;39895 B12288.199;40021 B12288.175;32599 B12288.200;32865 B12288.177;33379 B12288.201;34051 B12288.179;39126 B12288.202;39451 B12288.181;39895 B12288.203;40021 B12288.183;41128 B12288.204;41212 B12288.185;41911 B12288.205;41936 B12288.187;42113 B12288.206;42190 B12288.189;42255 B12288.207;42315 B12288.191"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10288 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2091061) 67108864, degreeTerms% "10288 1;10291 -1;19102 -1;20466 -1;21104 -1;21278 -1;27826 -1;29351 -1;31733 -1;31901 -1;32599 -1;32865 -1;33379 -2;34051 -2;39126 -1;39451 -1;39895 -2;40021 -2;27939 -1;29993 -1;35701 -1;37618 -1;41128 -1;41212 -1;41911 -1;41936 -1;42113 -1;42190 -1;42255 -1;42315 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10291 B12288.159;19102 B12288.192;20466 B12288.161;21104 B12288.193;21278 B12288.163;27826 B12288.194;29351 B12288.165;31733 B12288.195;31901 B12288.167;27939 B12288.196;29993 B12288.226;33379 B12288.197;34051 B12288.171;35701 B12288.198;37618 B12288.173;39895 B12288.199;40021 B12288.175;32599 B12288.200;32865 B12288.177;33379 B12288.201;34051 B12288.179;39126 B12288.202;39451 B12288.181;39895 B12288.203;40021 B12288.183;41128 B12288.204;41212 B12288.185;41911 B12288.205;41936 B12288.187;42113 B12288.206;42190 B12288.189;42255 B12288.207;42315 B12288.191"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10288 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (25803) 4194304, degreeTerms% "10288 1;10290 -1;25645 -1;27307 -1;27826 -2;29351 -2;31733 -1;31901 -1;29716 -2;37255 -2;35701 -2;37618 -2;39126 -2;39451 -2;39895 -2;40021 -2;36153 -1;42068 -1;42113 -2;42190 -2;42255 -1;42315 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10290 B12288.159;25645 B12288.208;27307 B12288.164;27826 B12288.194;29351 B12288.165;27826 B12288.209;29351 B12288.166;31733 B12288.195;31901 B12288.167;29716 B12288.210;37255 B12288.172;35701 B12288.198;37618 B12288.173;39126 B12288.211;39451 B12288.174;39895 B12288.199;40021 B12288.175;29716 B12288.212;37255 B12288.180;39126 B12288.202;39451 B12288.181;35701 B12288.213;37618 B12288.182;39895 B12288.203;40021 B12288.183;36153 B12288.214;42068 B12288.188;42113 B12288.206;42190 B12288.189;42113 B12288.215;42190 B12288.190;42255 B12288.207;42315 B12288.191"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10288 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1613475) 33554432, degreeTerms% "10288 1;10289 -1;26097 -1;28546 -1;27939 -1;29993 -1;32599 -1;32865 -1;33379 -1;34051 -1;29716 -1;37255 -1;35701 -1;37618 -1;39126 -1;39451 -1;39895 -1;40021 -1;33334 -1;40972 -1;41128 -2;41212 -2;41911 -1;41936 -1;36153 -1;42068 -1;42113 -2;42190 -2;42255 -1;42315 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10289 B12288.159;26097 B12288.216;28546 B12288.168;27939 B12288.196;29993 B12288.226;32599 B12288.217;32865 B12288.170;33379 B12288.197;34051 B12288.171;29716 B12288.210;37255 B12288.172;35701 B12288.198;37618 B12288.173;39126 B12288.211;39451 B12288.174;39895 B12288.199;40021 B12288.175;33334 B12288.218;40972 B12288.184;41128 B12288.204;41212 B12288.185;41128 B12288.219;41212 B12288.186;41911 B12288.205;41936 B12288.187;36153 B12288.214;42068 B12288.188;42113 B12288.206;42190 B12288.189;42113 B12288.215;42190 B12288.190;42255 B12288.207;42315 B12288.191"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10288 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1613475) 33554432, degreeTerms% "10288 1;10289 -1;26097 -1;28546 -1;32599 -1;32865 -1;27939 -1;29993 -1;33379 -1;34051 -1;29716 -1;37255 -1;39126 -1;39451 -1;35701 -1;37618 -1;39895 -1;40021 -1;33334 -1;40972 -1;41128 -2;41212 -2;41911 -1;41936 -1;36153 -1;42068 -1;42113 -2;42190 -2;42255 -1;42315 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10289 B12288.159;26097 B12288.216;28546 B12288.168;27939 B12288.196;29993 B12288.226;32599 B12288.217;32865 B12288.170;33379 B12288.197;34051 B12288.171;29716 B12288.210;37255 B12288.172;35701 B12288.198;37618 B12288.173;39126 B12288.211;39451 B12288.174;39895 B12288.199;40021 B12288.175;33334 B12288.218;40972 B12288.184;41128 B12288.204;41212 B12288.185;41128 B12288.219;41212 B12288.186;41911 B12288.205;41936 B12288.187;36153 B12288.214;42068 B12288.188;42113 B12288.206;42190 B12288.189;42113 B12288.215;42190 B12288.190;42255 B12288.207;42315 B12288.191"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10293 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-309159) 8388608, degreeTerms% "10293 1;10299 -1;18713 -1;20467 -1;20469 -1;21279 -1;27305 -1;29352 -1;29355 -1;31902 -1;28547 -1;30002 -1;32866 -1;34053 -1;37254 -1;37606 -1;39452 -1;40022 -1;28551 -1;32869 -1;30013 -1;34057 -1;37257 -1;39455 -1;37622 -1;40027 -1;40974 -1;41213 -1;41218 -1;41937 -1;42069 -1;42191 -1;42193 -1;42316 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10299 B12288.220;18713 B12288.160;20467 B12288.161;20469 B12288.162;21279 B12288.163;27305 B12288.164;29352 B12288.165;29355 B12288.166;31902 B12288.167;28547 B12288.168;30002 B12288.226;32866 B12288.170;34053 B12288.171;37254 B12288.172;37606 B12288.228;39452 B12288.174;40022 B12288.175;28551 B12288.176;32869 B12288.177;30013 B12288.178;34057 B12288.179;37257 B12288.180;39455 B12288.181;37622 B12288.182;40027 B12288.183;40974 B12288.184;41213 B12288.185;41218 B12288.186;41937 B12288.187;42069 B12288.188;42191 B12288.189;42193 B12288.190;42316 B12288.191"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12368
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12384

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10293 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1141735) 67108864, degreeTerms% "10293 1;10298 -1;19110 -1;20467 -1;21112 -1;21279 -1;27817 -1;29352 -1;31734 -1;31902 -1;27941 -1;30002 -1;33398 -1;34053 -1;35687 -1;37606 -1;39896 -1;40022 -1;32604 -1;32869 -1;33423 -1;34057 -1;39130 -1;39455 -1;39899 -1;40027 -1;41129 -1;41213 -1;41912 -1;41937 -1;42091 -1;42191 -1;42256 -1;42316 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10298 B12288.220;19110 B12288.192;20467 B12288.161;21112 B12288.193;21279 B12288.163;27817 B12288.194;29352 B12288.165;31734 B12288.195;31902 B12288.167;27941 B12288.229;30002 B12288.226;33398 B12288.197;34053 B12288.171;35687 B12288.198;37606 B12288.228;39896 B12288.199;40022 B12288.175;32604 B12288.200;32869 B12288.177;33423 B12288.201;34057 B12288.179;39130 B12288.202;39455 B12288.181;39899 B12288.203;40027 B12288.183;41129 B12288.204;41213 B12288.185;41912 B12288.205;41937 B12288.187;42091 B12288.206;42191 B12288.189;42256 B12288.207;42316 B12288.191"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10293 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1882095) 67108864, degreeTerms% "10293 1;10297 -1;19131 -1;20469 -1;21112 -1;21279 -1;27850 -1;29355 -1;31734 -1;31902 -1;32600 -1;32866 -1;33398 -1;34053 -1;39127 -1;39452 -1;39896 -1;40022 -1;27960 -1;30013 -1;33423 -1;34057 -1;35709 -1;37622 -1;39899 -1;40027 -1;41134 -1;41218 -1;41912 -1;41937 -1;42108 -1;42193 -1;42256 -1;42316 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10297 B12288.220;19131 B12288.222;20469 B12288.162;21112 B12288.193;21279 B12288.163;27850 B12288.209;29355 B12288.166;31734 B12288.195;31902 B12288.167;32600 B12288.217;32866 B12288.170;33398 B12288.197;34053 B12288.171;39127 B12288.211;39452 B12288.174;39896 B12288.199;40022 B12288.175;27960 B12288.223;30013 B12288.178;33423 B12288.201;34057 B12288.179;35709 B12288.213;37622 B12288.182;39899 B12288.203;40027 B12288.183;41134 B12288.219;41218 B12288.186;41912 B12288.205;41937 B12288.187;42108 B12288.215;42193 B12288.190;42256 B12288.207;42316 B12288.191"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10293 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-193897) 4194304, degreeTerms% "10293 1;10296 -1;25642 -1;27305 -1;27817 -1;29352 -1;27850 -1;29355 -1;31734 -1;31902 -1;29700 -1;37254 -1;35687 -1;37606 -1;39127 -1;39452 -1;39896 -1;40022 -1;29710 -1;37257 -1;39130 -1;39455 -1;35709 -1;37622 -1;39899 -1;40027 -1;36142 -1;42069 -1;42091 -1;42191 -1;42108 -1;42193 -1;42256 -1;42316 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10296 B12288.220;25642 B12288.208;27305 B12288.164;27817 B12288.194;29352 B12288.165;27850 B12288.209;29355 B12288.166;31734 B12288.195;31902 B12288.167;29700 B12288.210;37254 B12288.172;35687 B12288.198;37606 B12288.228;39127 B12288.211;39452 B12288.174;39896 B12288.199;40022 B12288.175;29710 B12288.212;37257 B12288.180;39130 B12288.202;39455 B12288.181;35709 B12288.213;37622 B12288.182;39899 B12288.203;40027 B12288.183;36142 B12288.214;42069 B12288.188;42091 B12288.206;42191 B12288.189;42108 B12288.215;42193 B12288.190;42256 B12288.207;42316 B12288.191"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10293 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (141447) 16777216, degreeTerms% "10293 1;10295 -1;26088 -1;28547 -1;27941 -1;30002 -1;32600 -1;32866 -1;33398 -1;34053 -1;29700 -1;37254 -1;35687 -1;37606 -1;39127 -1;39452 -1;39896 -1;40022 -1;33331 -1;40974 -1;41129 -1;41213 -1;41134 -1;41218 -1;41912 -1;41937 -1;36142 -1;42069 -1;42091 -1;42191 -1;42108 -1;42193 -1;42256 -1;42316 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10295 B12288.220;26088 B12288.216;28547 B12288.168;27941 B12288.229;30002 B12288.226;32600 B12288.217;32866 B12288.170;33398 B12288.197;34053 B12288.171;29700 B12288.210;37254 B12288.172;35687 B12288.198;37606 B12288.228;39127 B12288.211;39452 B12288.174;39896 B12288.199;40022 B12288.175;33331 B12288.218;40974 B12288.184;41129 B12288.204;41213 B12288.185;41134 B12288.219;41218 B12288.186;41912 B12288.205;41937 B12288.187;36142 B12288.214;42069 B12288.188;42091 B12288.206;42191 B12288.189;42108 B12288.215;42193 B12288.190;42256 B12288.207;42316 B12288.191"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10293 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1150457) 67108864, degreeTerms% "10293 1;10294 -1;26101 -1;28551 -1;32604 -1;32869 -1;27960 -1;30013 -1;33423 -1;34057 -1;29710 -1;37257 -1;39130 -1;39455 -1;35709 -1;37622 -1;39899 -1;40027 -1;33331 -1;40974 -1;41129 -1;41213 -1;41134 -1;41218 -1;41912 -1;41937 -1;36142 -1;42069 -1;42091 -1;42191 -1;42108 -1;42193 -1;42256 -1;42316 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10294 B12288.220;26101 B12288.225;28551 B12288.176;32604 B12288.200;32869 B12288.177;27960 B12288.223;30013 B12288.178;33423 B12288.201;34057 B12288.179;29710 B12288.212;37257 B12288.180;39130 B12288.202;39455 B12288.181;35709 B12288.213;37622 B12288.182;39899 B12288.203;40027 B12288.183;33331 B12288.218;40974 B12288.184;41129 B12288.204;41213 B12288.185;41134 B12288.219;41218 B12288.186;41912 B12288.205;41937 B12288.187;36142 B12288.214;42069 B12288.188;42091 B12288.206;42191 B12288.189;42108 B12288.215;42193 B12288.190;42256 B12288.207;42316 B12288.191"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10300 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-5770935) 33554432, degreeTerms% "10300 1;10306 -1;18714 -1;20468 -1;20470 -1;21281 -1;27308 -1;29354 -1;29356 -1;31904 -1;28548 -1;30011 -1;32867 -1;34054 -1;37256 -1;37619 -1;39453 -1;40023 -1;28549 -1;32868 -1;30012 -1;34056 -1;37259 -1;39456 -1;37623 -1;40028 -1;40973 -1;41214 -1;41217 -1;41938 -1;42070 -1;42192 -1;42194 -1;42317 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10306 B12288.220;18714 B12288.160;20468 B12288.161;20470 B12288.162;21281 B12288.163;27308 B12288.164;29354 B12288.165;29356 B12288.166;31904 B12288.167;28548 B12288.168;30011 B12288.169;32867 B12288.170;34054 B12288.171;37256 B12288.172;37619 B12288.173;39453 B12288.174;40023 B12288.175;28549 B12288.176;32868 B12288.177;30012 B12288.178;34056 B12288.179;37259 B12288.180;39456 B12288.181;37623 B12288.182;40028 B12288.183;40973 B12288.184;41214 B12288.185;41217 B12288.186;41938 B12288.187;42070 B12288.188;42192 B12288.189;42194 B12288.190;42317 B12288.191"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10300 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1011657) 16777216, degreeTerms% "10300 1;10305 -1;19117 -1;20468 -1;21119 -1;21281 -1;27841 -1;29354 -1;31736 -1;31904 -1;27949 -1;30011 -1;33406 -1;34054 -1;35694 -1;37619 -1;39897 -1;40023 -1;32602 -1;32868 -1;33421 -1;34056 -1;39131 -1;39456 -1;39900 -1;40028 -1;41130 -1;41214 -1;41913 -1;41938 -1;42112 -1;42192 -1;42257 -1;42317 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10305 B12288.220;19117 B12288.192;20468 B12288.161;21119 B12288.193;21281 B12288.163;27841 B12288.194;29354 B12288.165;31736 B12288.195;31904 B12288.167;27949 B12288.229;30011 B12288.169;33406 B12288.197;34054 B12288.171;35694 B12288.198;37619 B12288.173;39897 B12288.199;40023 B12288.175;32602 B12288.200;32868 B12288.177;33421 B12288.201;34056 B12288.179;39131 B12288.202;39456 B12288.181;39900 B12288.203;40028 B12288.183;41130 B12288.204;41214 B12288.185;41913 B12288.205;41938 B12288.187;42112 B12288.206;42192 B12288.189;42257 B12288.207;42317 B12288.191"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10300 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1634493) 33554432, degreeTerms% "10300 1;10304 -1;19132 -1;20470 -1;21119 -1;21281 -1;27852 -1;29356 -1;31736 -1;31904 -1;32601 -1;32867 -1;33406 -1;34054 -1;39128 -1;39453 -1;39897 -1;40023 -1;27958 -1;30012 -1;33421 -1;34056 -1;35711 -1;37623 -1;39900 -1;40028 -1;41133 -1;41217 -1;41913 -1;41938 -1;42111 -1;42194 -1;42257 -1;42317 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10304 B12288.220;19132 B12288.222;20470 B12288.162;21119 B12288.193;21281 B12288.163;27852 B12288.209;29356 B12288.166;31736 B12288.195;31904 B12288.167;32601 B12288.217;32867 B12288.170;33406 B12288.197;34054 B12288.171;39128 B12288.211;39453 B12288.174;39897 B12288.199;40023 B12288.175;27958 B12288.223;30012 B12288.178;33421 B12288.201;34056 B12288.179;35711 B12288.213;37623 B12288.182;39900 B12288.203;40028 B12288.183;41133 B12288.230;41217 B12288.186;41913 B12288.205;41938 B12288.187;42111 B12288.215;42194 B12288.190;42257 B12288.207;42317 B12288.191"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10300 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3178525) 33554432, degreeTerms% "10300 1;10303 -1;25646 -1;27308 -1;27841 -1;29354 -1;27852 -1;29356 -1;31736 -1;31904 -1;29715 -1;37256 -1;35694 -1;37619 -1;39128 -1;39453 -1;39897 -1;40023 -1;29713 -1;37259 -1;39131 -1;39456 -1;35711 -1;37623 -1;39900 -1;40028 -1;36150 -1;42070 -1;42112 -1;42192 -1;42111 -1;42194 -1;42257 -1;42317 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10303 B12288.220;25646 B12288.208;27308 B12288.164;27841 B12288.194;29354 B12288.165;27852 B12288.209;29356 B12288.166;31736 B12288.195;31904 B12288.167;29715 B12288.210;37256 B12288.172;35694 B12288.198;37619 B12288.173;39128 B12288.211;39453 B12288.174;39897 B12288.199;40023 B12288.175;29713 B12288.212;37259 B12288.180;39131 B12288.202;39456 B12288.181;35711 B12288.213;37623 B12288.182;39900 B12288.203;40028 B12288.183;36150 B12288.231;42070 B12288.188;42112 B12288.206;42192 B12288.189;42111 B12288.215;42194 B12288.190;42257 B12288.207;42317 B12288.191"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10300 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (8264251) 67108864, degreeTerms% "10300 1;10302 -1;26093 -1;28548 -1;27949 -1;30011 -1;32601 -1;32867 -1;33406 -1;34054 -1;29715 -1;37256 -1;35694 -1;37619 -1;39128 -1;39453 -1;39897 -1;40023 -1;33313 -1;40973 -1;41130 -1;41214 -1;41133 -1;41217 -1;41913 -1;41938 -1;36150 -1;42070 -1;42112 -1;42192 -1;42111 -1;42194 -1;42257 -1;42317 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10302 B12288.220;26093 B12288.216;28548 B12288.168;27949 B12288.229;30011 B12288.169;32601 B12288.217;32867 B12288.170;33406 B12288.197;34054 B12288.171;29715 B12288.210;37256 B12288.172;35694 B12288.198;37619 B12288.173;39128 B12288.211;39453 B12288.174;39897 B12288.199;40023 B12288.175;33313 B12288.232;40973 B12288.184;41130 B12288.204;41214 B12288.185;41133 B12288.230;41217 B12288.186;41913 B12288.205;41938 B12288.187;36150 B12288.231;42070 B12288.188;42112 B12288.206;42192 B12288.189;42111 B12288.215;42194 B12288.190;42257 B12288.207;42317 B12288.191"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10300 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-739103) 33554432, degreeTerms% "10300 1;10301 -1;26075 -1;28549 -1;32602 -1;32868 -1;27958 -1;30012 -1;33421 -1;34056 -1;29713 -1;37259 -1;39131 -1;39456 -1;35711 -1;37623 -1;39900 -1;40028 -1;33313 -1;40973 -1;41130 -1;41214 -1;41133 -1;41217 -1;41913 -1;41938 -1;36150 -1;42070 -1;42112 -1;42192 -1;42111 -1;42194 -1;42257 -1;42317 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10301 B12288.220;26075 B12288.225;28549 B12288.176;32602 B12288.200;32868 B12288.177;27958 B12288.223;30012 B12288.178;33421 B12288.201;34056 B12288.179;29713 B12288.212;37259 B12288.180;39131 B12288.202;39456 B12288.181;35711 B12288.213;37623 B12288.182;39900 B12288.203;40028 B12288.183;33313 B12288.232;40973 B12288.184;41130 B12288.204;41214 B12288.185;41133 B12288.230;41217 B12288.186;41913 B12288.205;41938 B12288.187;36150 B12288.231;42070 B12288.188;42112 B12288.206;42192 B12288.189;42111 B12288.215;42194 B12288.190;42257 B12288.207;42317 B12288.191"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10307 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (2048983) 67108864, degreeTerms% "10307 1;10313 -1;18715 -1;20471 -1;20478 -1;21282 -1;27309 -1;29368 -1;29377 -1;31906 -1;28533 -1;29988 -1;32852 -1;34038 -1;37261 -1;37624 -1;39459 -1;40029 -1;28560 -1;32871 -1;30015 -1;34059 -1;37280 -1;39469 -1;37632 -1;40040 -1;40961 -1;41198 -1;41219 -1;41939 -1;42071 -1;42195 -1;42202 -1;42318 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10313 B12288.220;18715 B12288.160;20471 B12288.161;20478 B12288.162;21282 B12288.163;27309 B12288.164;29368 B12288.165;29377 B12288.166;31906 B12288.167;28533 B12288.168;29988 B12288.169;32852 B12288.170;34038 B12288.171;37261 B12288.172;37624 B12288.173;39459 B12288.174;40029 B12288.175;28560 B12288.176;32871 B12288.177;30015 B12288.178;34059 B12288.179;37280 B12288.180;39469 B12288.181;37632 B12288.182;40040 B12288.183;40961 B12288.184;41198 B12288.185;41219 B12288.186;41939 B12288.187;42071 B12288.188;42195 B12288.189;42202 B12288.190;42318 B12288.191"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10307 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (783815) 67108864, degreeTerms% "10307 1;10312 -1;19133 -1;20471 -1;21129 -1;21282 -1;27853 -1;29368 -1;31738 -1;31906 -1;27952 -1;29988 -1;33412 -1;34038 -1;35719 -1;37624 -1;39901 -1;40029 -1;32606 -1;32871 -1;33425 -1;34059 -1;39144 -1;39469 -1;39909 -1;40040 -1;41121 -1;41198 -1;41907 -1;41939 -1;42123 -1;42195 -1;42258 -1;42318 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10312 B12288.220;19133 B12288.192;20471 B12288.161;21129 B12288.193;21282 B12288.163;27853 B12288.194;29368 B12288.165;31738 B12288.195;31906 B12288.167;27952 B12288.196;29988 B12288.169;33412 B12288.197;34038 B12288.171;35719 B12288.198;37624 B12288.173;39901 B12288.199;40029 B12288.175;32606 B12288.200;32871 B12288.177;33425 B12288.201;34059 B12288.179;39144 B12288.202;39469 B12288.181;39909 B12288.203;40040 B12288.183;41121 B12288.233;41198 B12288.185;41907 B12288.234;41939 B12288.187;42123 B12288.235;42195 B12288.189;42258 B12288.207;42318 B12288.191"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10307 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1231263) 33554432, degreeTerms% "10307 1;10311 -1;19137 -1;20478 -1;21129 -1;21282 -1;27858 -1;29377 -1;31738 -1;31906 -1;32587 -1;32852 -1;33412 -1;34038 -1;39134 -1;39459 -1;39901 -1;40029 -1;27961 -1;30015 -1;33425 -1;34059 -1;35725 -1;37632 -1;39909 -1;40040 -1;41125 -1;41219 -1;41907 -1;41939 -1;42126 -1;42202 -1;42258 -1;42318 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10311 B12288.220;19137 B12288.222;20478 B12288.162;21129 B12288.193;21282 B12288.163;27858 B12288.209;29377 B12288.166;31738 B12288.195;31906 B12288.167;32587 B12288.217;32852 B12288.170;33412 B12288.197;34038 B12288.171;39134 B12288.211;39459 B12288.174;39901 B12288.199;40029 B12288.175;27961 B12288.223;30015 B12288.178;33425 B12288.201;34059 B12288.179;35725 B12288.213;37632 B12288.182;39909 B12288.203;40040 B12288.183;41125 B12288.224;41219 B12288.186;41907 B12288.234;41939 B12288.187;42126 B12288.236;42202 B12288.190;42258 B12288.207;42318 B12288.191"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10307 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-722937) 67108864, degreeTerms% "10307 1;10310 -1;25659 -1;27309 -1;27853 -1;29368 -1;27858 -1;29377 -1;31738 -1;31906 -1;29733 -1;37261 -1;35719 -1;37624 -1;39134 -1;39459 -1;39901 -1;40029 -1;29753 -1;37280 -1;39144 -1;39469 -1;35725 -1;37632 -1;39909 -1;40040 -1;36159 -1;42071 -1;42123 -1;42195 -1;42126 -1;42202 -1;42258 -1;42318 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10310 B12288.220;25659 B12288.208;27309 B12288.164;27853 B12288.194;29368 B12288.165;27858 B12288.209;29377 B12288.166;31738 B12288.195;31906 B12288.167;29733 B12288.210;37261 B12288.172;35719 B12288.198;37624 B12288.173;39134 B12288.211;39459 B12288.174;39901 B12288.199;40029 B12288.175;29753 B12288.212;37280 B12288.180;39144 B12288.202;39469 B12288.181;35725 B12288.213;37632 B12288.182;39909 B12288.203;40040 B12288.183;36159 B12288.214;42071 B12288.188;42123 B12288.235;42195 B12288.189;42126 B12288.236;42202 B12288.190;42258 B12288.207;42318 B12288.191"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10307 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3960611) 67108864, degreeTerms% "10307 1;10309 -1;26061 -1;28533 -1;27952 -1;29988 -1;32587 -1;32852 -1;33412 -1;34038 -1;29733 -1;37261 -1;35719 -1;37624 -1;39134 -1;39459 -1;39901 -1;40029 -1;33315 -1;40961 -1;41121 -1;41198 -1;41125 -1;41219 -1;41907 -1;41939 -1;36159 -1;42071 -1;42123 -1;42195 -1;42126 -1;42202 -1;42258 -1;42318 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10309 B12288.220;26061 B12288.216;28533 B12288.168;27952 B12288.196;29988 B12288.169;32587 B12288.217;32852 B12288.170;33412 B12288.197;34038 B12288.171;29733 B12288.210;37261 B12288.172;35719 B12288.198;37624 B12288.173;39134 B12288.211;39459 B12288.174;39901 B12288.199;40029 B12288.175;33315 B12288.218;40961 B12288.184;41121 B12288.233;41198 B12288.185;41125 B12288.224;41219 B12288.186;41907 B12288.234;41939 B12288.187;36159 B12288.214;42071 B12288.188;42123 B12288.235;42195 B12288.189;42126 B12288.236;42202 B12288.190;42258 B12288.207;42318 B12288.191"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12384
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12400

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10307 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1823925) 33554432, degreeTerms% "10307 1;10308 -1;26105 -1;28560 -1;32606 -1;32871 -1;27961 -1;30015 -1;33425 -1;34059 -1;29753 -1;37280 -1;39144 -1;39469 -1;35725 -1;37632 -1;39909 -1;40040 -1;33315 -1;40961 -1;41121 -1;41198 -1;41125 -1;41219 -1;41907 -1;41939 -1;36159 -1;42071 -1;42123 -1;42195 -1;42126 -1;42202 -1;42258 -1;42318 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10308 B12288.220;26105 B12288.225;28560 B12288.176;32606 B12288.200;32871 B12288.177;27961 B12288.223;30015 B12288.178;33425 B12288.201;34059 B12288.179;29753 B12288.212;37280 B12288.180;39144 B12288.202;39469 B12288.181;35725 B12288.213;37632 B12288.182;39909 B12288.203;40040 B12288.183;33315 B12288.218;40961 B12288.184;41121 B12288.233;41198 B12288.185;41125 B12288.224;41219 B12288.186;41907 B12288.234;41939 B12288.187;36159 B12288.214;42071 B12288.188;42123 B12288.235;42195 B12288.189;42126 B12288.236;42202 B12288.190;42258 B12288.207;42318 B12288.191"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10314 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-9533753) 67108864, degreeTerms% "10314 1;10318 -1;18716 -1;20472 -2;21283 -1;27310 -1;29369 -2;31907 -1;28536 -2;29991 -2;32855 -2;34040 -2;37263 -2;37625 -2;39460 -2;40030 -2;40962 -1;41200 -2;41940 -1;42072 -1;42196 -2;42319 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10318 B12288.159;18716 B12288.160;20472 B12288.161;20472 B12288.162;21283 B12288.163;27310 B12288.164;29369 B12288.165;29369 B12288.166;31907 B12288.167;28536 B12288.168;29991 B12288.169;32855 B12288.170;34040 B12288.171;37263 B12288.172;37625 B12288.173;39460 B12288.174;40030 B12288.175;28536 B12288.176;32855 B12288.177;29991 B12288.178;34040 B12288.179;37263 B12288.180;39460 B12288.181;37625 B12288.182;40030 B12288.183;40962 B12288.184;41200 B12288.185;41200 B12288.186;41940 B12288.187;42072 B12288.188;42196 B12288.189;42196 B12288.190;42319 B12288.191"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10314 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (406927) 16777216, degreeTerms% "10314 1;10317 -1;19134 -1;20472 -1;21130 -1;21283 -1;27854 -1;29369 -1;31739 -1;31907 -1;27954 -1;29991 -1;33414 -2;34040 -2;35721 -1;37625 -1;39902 -2;40030 -2;32589 -1;32855 -1;39135 -1;39460 -1;41122 -1;41200 -1;41908 -1;41940 -1;42124 -1;42196 -1;42259 -1;42319 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10317 B12288.159;19134 B12288.192;20472 B12288.161;21130 B12288.193;21283 B12288.163;27854 B12288.194;29369 B12288.165;31739 B12288.195;31907 B12288.167;27954 B12288.196;29991 B12288.169;33414 B12288.197;34040 B12288.171;35721 B12288.198;37625 B12288.173;39902 B12288.199;40030 B12288.175;32589 B12288.200;32855 B12288.177;33414 B12288.201;34040 B12288.179;39135 B12288.202;39460 B12288.181;39902 B12288.203;40030 B12288.183;41122 B12288.237;41200 B12288.185;41908 B12288.234;41940 B12288.187;42124 B12288.235;42196 B12288.189;42259 B12288.207;42319 B12288.191"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10314 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (406927) 16777216, degreeTerms% "10314 1;10317 -1;19134 -1;20472 -1;21130 -1;21283 -1;27854 -1;29369 -1;31739 -1;31907 -1;32589 -1;32855 -1;33414 -2;34040 -2;39135 -1;39460 -1;39902 -2;40030 -2;27954 -1;29991 -1;35721 -1;37625 -1;41122 -1;41200 -1;41908 -1;41940 -1;42124 -1;42196 -1;42259 -1;42319 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10317 B12288.159;19134 B12288.192;20472 B12288.161;21130 B12288.193;21283 B12288.163;27854 B12288.194;29369 B12288.165;31739 B12288.195;31907 B12288.167;27954 B12288.196;29991 B12288.169;33414 B12288.197;34040 B12288.171;35721 B12288.198;37625 B12288.173;39902 B12288.199;40030 B12288.175;32589 B12288.200;32855 B12288.177;33414 B12288.201;34040 B12288.179;39135 B12288.202;39460 B12288.181;39902 B12288.203;40030 B12288.183;41122 B12288.237;41200 B12288.185;41908 B12288.234;41940 B12288.187;42124 B12288.235;42196 B12288.189;42259 B12288.207;42319 B12288.191"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10314 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-10474913) 67108864, degreeTerms% "10314 1;10316 -1;25660 -1;27310 -1;27854 -2;29369 -2;31739 -1;31907 -1;29738 -2;37263 -2;35721 -2;37625 -2;39135 -2;39460 -2;39902 -2;40030 -2;36161 -1;42072 -1;42124 -2;42196 -2;42259 -1;42319 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10316 B12288.159;25660 B12288.208;27310 B12288.164;27854 B12288.194;29369 B12288.165;27854 B12288.209;29369 B12288.166;31739 B12288.195;31907 B12288.167;29738 B12288.210;37263 B12288.172;35721 B12288.198;37625 B12288.173;39135 B12288.211;39460 B12288.174;39902 B12288.199;40030 B12288.175;29738 B12288.212;37263 B12288.180;39135 B12288.202;39460 B12288.181;35721 B12288.213;37625 B12288.182;39902 B12288.203;40030 B12288.183;36161 B12288.214;42072 B12288.188;42124 B12288.235;42196 B12288.189;42124 B12288.236;42196 B12288.190;42259 B12288.207;42319 B12288.191"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10314 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2274575) 67108864, degreeTerms% "10314 1;10315 -1;26069 -1;28536 -1;27954 -1;29991 -1;32589 -1;32855 -1;33414 -1;34040 -1;29738 -1;37263 -1;35721 -1;37625 -1;39135 -1;39460 -1;39902 -1;40030 -1;33317 -1;40962 -1;41122 -2;41200 -2;41908 -1;41940 -1;36161 -1;42072 -1;42124 -2;42196 -2;42259 -1;42319 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10315 B12288.159;26069 B12288.216;28536 B12288.168;27954 B12288.196;29991 B12288.169;32589 B12288.217;32855 B12288.170;33414 B12288.197;34040 B12288.171;29738 B12288.210;37263 B12288.172;35721 B12288.198;37625 B12288.173;39135 B12288.211;39460 B12288.174;39902 B12288.199;40030 B12288.175;33317 B12288.218;40962 B12288.184;41122 B12288.237;41200 B12288.185;41122 B12288.224;41200 B12288.186;41908 B12288.234;41940 B12288.187;36161 B12288.214;42072 B12288.188;42124 B12288.235;42196 B12288.189;42124 B12288.236;42196 B12288.190;42259 B12288.207;42319 B12288.191"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10314 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2274575) 67108864, degreeTerms% "10314 1;10315 -1;26069 -1;28536 -1;32589 -1;32855 -1;27954 -1;29991 -1;33414 -1;34040 -1;29738 -1;37263 -1;39135 -1;39460 -1;35721 -1;37625 -1;39902 -1;40030 -1;33317 -1;40962 -1;41122 -2;41200 -2;41908 -1;41940 -1;36161 -1;42072 -1;42124 -2;42196 -2;42259 -1;42319 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10315 B12288.159;26069 B12288.216;28536 B12288.168;27954 B12288.196;29991 B12288.169;32589 B12288.217;32855 B12288.170;33414 B12288.197;34040 B12288.171;29738 B12288.210;37263 B12288.172;35721 B12288.198;37625 B12288.173;39135 B12288.211;39460 B12288.174;39902 B12288.199;40030 B12288.175;33317 B12288.218;40962 B12288.184;41122 B12288.237;41200 B12288.185;41122 B12288.224;41200 B12288.186;41908 B12288.234;41940 B12288.187;36161 B12288.214;42072 B12288.188;42124 B12288.235;42196 B12288.189;42124 B12288.236;42196 B12288.190;42259 B12288.207;42319 B12288.191"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10319 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2389795) 33554432, degreeTerms% "10319 1;10325 -1;18718 -1;20473 -1;20480 -1;21284 -1;27315 -1;29370 -1;29378 -1;31908 -1;28537 -1;29992 -1;32856 -1;34041 -1;37265 -1;37626 -1;39461 -1;40032 -1;28561 -1;32872 -1;29995 -1;34060 -1;37282 -1;39470 -1;37627 -1;40042 -1;40964 -1;41202 -1;41221 -1;41945 -1;42075 -1;42197 -1;42203 -1;42320 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10325 B12288.220;18718 B12288.160;20473 B12288.161;20480 B12288.162;21284 B12288.163;27315 B12288.164;29370 B12288.165;29378 B12288.166;31908 B12288.167;28537 B12288.168;29992 B12288.169;32856 B12288.170;34041 B12288.171;37265 B12288.172;37626 B12288.173;39461 B12288.174;40032 B12288.175;28561 B12288.176;32872 B12288.177;29995 B12288.227;34060 B12288.179;37282 B12288.180;39470 B12288.181;37627 B12288.238;40042 B12288.183;40964 B12288.184;41202 B12288.185;41221 B12288.186;41945 B12288.187;42075 B12288.188;42197 B12288.189;42203 B12288.190;42320 B12288.191"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10319 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (1949745) 67108864, degreeTerms% "10319 1;10324 -1;19103 -1;20473 -1;21105 -1;21284 -1;27827 -1;29370 -1;31740 -1;31908 -1;27938 -1;29992 -1;33378 -1;34041 -1;35704 -1;37626 -1;39903 -1;40032 -1;32607 -1;32872 -1;33380 -1;34060 -1;39145 -1;39470 -1;39910 -1;40042 -1;41123 -1;41202 -1;41909 -1;41945 -1;42125 -1;42197 -1;42260 -1;42320 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10324 B12288.220;19103 B12288.192;20473 B12288.161;21105 B12288.193;21284 B12288.163;27827 B12288.194;29370 B12288.165;31740 B12288.195;31908 B12288.167;27938 B12288.196;29992 B12288.169;33378 B12288.197;34041 B12288.171;35704 B12288.198;37626 B12288.173;39903 B12288.199;40032 B12288.175;32607 B12288.200;32872 B12288.177;33380 B12288.201;34060 B12288.179;39145 B12288.202;39470 B12288.181;39910 B12288.203;40042 B12288.183;41123 B12288.237;41202 B12288.185;41909 B12288.234;41945 B12288.187;42125 B12288.235;42197 B12288.189;42260 B12288.207;42320 B12288.191"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10319 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-61611) 16777216, degreeTerms% "10319 1;10323 -1;19104 -1;20480 -1;21105 -1;21284 -1;27828 -1;29378 -1;31740 -1;31908 -1;32590 -1;32856 -1;33378 -1;34041 -1;39136 -1;39461 -1;39903 -1;40032 -1;27940 -1;29995 -1;33380 -1;34060 -1;35707 -1;37627 -1;39910 -1;40042 -1;41127 -1;41221 -1;41909 -1;41945 -1;42127 -1;42203 -1;42260 -1;42320 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10323 B12288.220;19104 B12288.222;20480 B12288.162;21105 B12288.193;21284 B12288.163;27828 B12288.209;29378 B12288.166;31740 B12288.195;31908 B12288.167;32590 B12288.217;32856 B12288.170;33378 B12288.197;34041 B12288.171;39136 B12288.211;39461 B12288.174;39903 B12288.199;40032 B12288.175;27940 B12288.223;29995 B12288.227;33380 B12288.201;34060 B12288.179;35707 B12288.213;37627 B12288.238;39910 B12288.203;40042 B12288.183;41127 B12288.224;41221 B12288.186;41909 B12288.234;41945 B12288.187;42127 B12288.236;42203 B12288.190;42260 B12288.207;42320 B12288.191"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10319 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-410193) 8388608, degreeTerms% "10319 1;10322 -1;25661 -1;27315 -1;27827 -1;29370 -1;27828 -1;29378 -1;31740 -1;31908 -1;29737 -1;37265 -1;35704 -1;37626 -1;39136 -1;39461 -1;39903 -1;40032 -1;29752 -1;37282 -1;39145 -1;39470 -1;35707 -1;37627 -1;39910 -1;40042 -1;36163 -1;42075 -1;42125 -1;42197 -1;42127 -1;42203 -1;42260 -1;42320 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10322 B12288.220;25661 B12288.208;27315 B12288.164;27827 B12288.194;29370 B12288.165;27828 B12288.209;29378 B12288.166;31740 B12288.195;31908 B12288.167;29737 B12288.210;37265 B12288.172;35704 B12288.198;37626 B12288.173;39136 B12288.211;39461 B12288.174;39903 B12288.199;40032 B12288.175;29752 B12288.212;37282 B12288.180;39145 B12288.202;39470 B12288.181;35707 B12288.213;37627 B12288.238;39910 B12288.203;40042 B12288.183;36163 B12288.214;42075 B12288.188;42125 B12288.235;42197 B12288.189;42127 B12288.236;42203 B12288.190;42260 B12288.207;42320 B12288.191"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10319 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (1734643) 33554432, degreeTerms% "10319 1;10321 -1;26066 -1;28537 -1;27938 -1;29992 -1;32590 -1;32856 -1;33378 -1;34041 -1;29737 -1;37265 -1;35704 -1;37626 -1;39136 -1;39461 -1;39903 -1;40032 -1;33322 -1;40964 -1;41123 -1;41202 -1;41127 -1;41221 -1;41909 -1;41945 -1;36163 -1;42075 -1;42125 -1;42197 -1;42127 -1;42203 -1;42260 -1;42320 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10321 B12288.220;26066 B12288.216;28537 B12288.168;27938 B12288.196;29992 B12288.169;32590 B12288.217;32856 B12288.170;33378 B12288.197;34041 B12288.171;29737 B12288.210;37265 B12288.172;35704 B12288.198;37626 B12288.173;39136 B12288.211;39461 B12288.174;39903 B12288.199;40032 B12288.175;33322 B12288.218;40964 B12288.184;41123 B12288.237;41202 B12288.185;41127 B12288.224;41221 B12288.186;41909 B12288.234;41945 B12288.187;36163 B12288.214;42075 B12288.188;42125 B12288.235;42197 B12288.189;42127 B12288.236;42203 B12288.190;42260 B12288.207;42320 B12288.191"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10319 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2959297) 67108864, degreeTerms% "10319 1;10320 -1;26099 -1;28561 -1;32607 -1;32872 -1;27940 -1;29995 -1;33380 -1;34060 -1;29752 -1;37282 -1;39145 -1;39470 -1;35707 -1;37627 -1;39910 -1;40042 -1;33322 -1;40964 -1;41123 -1;41202 -1;41127 -1;41221 -1;41909 -1;41945 -1;36163 -1;42075 -1;42125 -1;42197 -1;42127 -1;42203 -1;42260 -1;42320 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10320 B12288.220;26099 B12288.225;28561 B12288.176;32607 B12288.200;32872 B12288.177;27940 B12288.223;29995 B12288.227;33380 B12288.201;34060 B12288.179;29752 B12288.212;37282 B12288.180;39145 B12288.202;39470 B12288.181;35707 B12288.213;37627 B12288.238;39910 B12288.203;40042 B12288.183;33322 B12288.218;40964 B12288.184;41123 B12288.237;41202 B12288.185;41127 B12288.224;41221 B12288.186;41909 B12288.234;41945 B12288.187;36163 B12288.214;42075 B12288.188;42125 B12288.235;42197 B12288.189;42127 B12288.236;42203 B12288.190;42260 B12288.207;42320 B12288.191"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10326 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3476411) 67108864, degreeTerms% "10326 1;10332 -1;18719 -1;20474 -1;20484 -1;21285 -1;27312 -1;29371 -1;29382 -1;31909 -1;28538 -1;29994 -1;32857 -1;34043 -1;37264 -1;37607 -1;39462 -1;40033 -1;28566 -1;32876 -1;30018 -1;34066 -1;37284 -1;39474 -1;37636 -1;40048 -1;40966 -1;41203 -1;41227 -1;41946 -1;42076 -1;42198 -1;42206 -1;42321 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10332 B12288.220;18719 B12288.160;20474 B12288.161;20484 B12288.162;21285 B12288.163;27312 B12288.164;29371 B12288.165;29382 B12288.166;31909 B12288.167;28538 B12288.168;29994 B12288.169;32857 B12288.170;34043 B12288.171;37264 B12288.172;37607 B12288.228;39462 B12288.174;40033 B12288.175;28566 B12288.176;32876 B12288.177;30018 B12288.178;34066 B12288.179;37284 B12288.180;39474 B12288.181;37636 B12288.182;40048 B12288.183;40966 B12288.184;41203 B12288.185;41227 B12288.186;41946 B12288.187;42076 B12288.188;42198 B12288.189;42206 B12288.190;42321 B12288.191"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10326 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2699315) 67108864, degreeTerms% "10326 1;10331 -1;19111 -1;20474 -1;21113 -1;21285 -1;27818 -1;29371 -1;31741 -1;31909 -1;27938 -1;29994 -1;33397 -1;34043 -1;35689 -1;37607 -1;39904 -1;40033 -1;32612 -1;32876 -1;33428 -1;34066 -1;39149 -1;39474 -1;39914 -1;40048 -1;41123 -1;41203 -1;41910 -1;41946 -1;42094 -1;42198 -1;42261 -1;42321 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10331 B12288.220;19111 B12288.192;20474 B12288.161;21113 B12288.193;21285 B12288.163;27818 B12288.194;29371 B12288.165;31741 B12288.195;31909 B12288.167;27938 B12288.229;29994 B12288.169;33397 B12288.197;34043 B12288.171;35689 B12288.198;37607 B12288.228;39904 B12288.199;40033 B12288.175;32612 B12288.200;32876 B12288.177;33428 B12288.201;34066 B12288.179;39149 B12288.202;39474 B12288.181;39914 B12288.203;40048 B12288.183;41123 B12288.239;41203 B12288.185;41910 B12288.221;41946 B12288.187;42094 B12288.206;42198 B12288.189;42261 B12288.207;42321 B12288.191"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10326 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1469867) 33554432, degreeTerms% "10326 1;10330 -1;19138 -1;20484 -1;21113 -1;21285 -1;27859 -1;29382 -1;31741 -1;31909 -1;32591 -1;32857 -1;33397 -1;34043 -1;39137 -1;39462 -1;39904 -1;40033 -1;27963 -1;30018 -1;33428 -1;34066 -1;35718 -1;37636 -1;39914 -1;40048 -1;41132 -1;41227 -1;41910 -1;41946 -1;42122 -1;42206 -1;42261 -1;42321 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10330 B12288.220;19138 B12288.222;20484 B12288.162;21113 B12288.193;21285 B12288.163;27859 B12288.209;29382 B12288.166;31741 B12288.195;31909 B12288.167;32591 B12288.217;32857 B12288.170;33397 B12288.197;34043 B12288.171;39137 B12288.211;39462 B12288.174;39904 B12288.199;40033 B12288.175;27963 B12288.223;30018 B12288.178;33428 B12288.201;34066 B12288.179;35718 B12288.213;37636 B12288.182;39914 B12288.203;40048 B12288.183;41132 B12288.224;41227 B12288.186;41910 B12288.221;41946 B12288.187;42122 B12288.215;42206 B12288.190;42261 B12288.207;42321 B12288.191"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12400
end
end

/- ENReplay.Batches.Degree.B0194 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows12416

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10326 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-5626537) 67108864, degreeTerms% "10326 1;10329 -1;25650 -1;27312 -1;27818 -1;29371 -1;27859 -1;29382 -1;31741 -1;31909 -1;29703 -1;37264 -1;35689 -1;37607 -1;39137 -1;39462 -1;39904 -1;40033 -1;29725 -1;37284 -1;39149 -1;39474 -1;35718 -1;37636 -1;39914 -1;40048 -1;36144 -1;42076 -1;42094 -1;42198 -1;42122 -1;42206 -1;42261 -1;42321 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10329 B12288.220;25650 B12288.208;27312 B12288.164;27818 B12288.194;29371 B12288.165;27859 B12288.209;29382 B12288.166;31741 B12288.195;31909 B12288.167;29703 B12288.210;37264 B12288.172;35689 B12288.198;37607 B12288.228;39137 B12288.211;39462 B12288.174;39904 B12288.199;40033 B12288.175;29725 B12288.212;37284 B12288.180;39149 B12288.202;39474 B12288.181;35718 B12288.213;37636 B12288.182;39914 B12288.203;40048 B12288.183;36144 B12288.214;42076 B12288.188;42094 B12288.206;42198 B12288.189;42122 B12288.215;42206 B12288.190;42261 B12288.207;42321 B12288.191"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10326 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-937347) 67108864, degreeTerms% "10326 1;10328 -1;26064 -1;28538 -1;27938 -1;29994 -1;32591 -1;32857 -1;33397 -1;34043 -1;29703 -1;37264 -1;35689 -1;37607 -1;39137 -1;39462 -1;39904 -1;40033 -1;33319 -1;40966 -1;41123 -1;41203 -1;41132 -1;41227 -1;41910 -1;41946 -1;36144 -1;42076 -1;42094 -1;42198 -1;42122 -1;42206 -1;42261 -1;42321 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10328 B12288.220;26064 B12288.216;28538 B12288.168;27938 B12288.229;29994 B12288.169;32591 B12288.217;32857 B12288.170;33397 B12288.197;34043 B12288.171;29703 B12288.210;37264 B12288.172;35689 B12288.198;37607 B12288.228;39137 B12288.211;39462 B12288.174;39904 B12288.199;40033 B12288.175;33319 B12288.218;40966 B12288.184;41123 B12288.239;41203 B12288.185;41132 B12288.224;41227 B12288.186;41910 B12288.221;41946 B12288.187;36144 B12288.214;42076 B12288.188;42094 B12288.206;42198 B12288.189;42122 B12288.215;42206 B12288.190;42261 B12288.207;42321 B12288.191"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10326 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (2668123) 67108864, degreeTerms% "10326 1;10327 -1;26104 -1;28566 -1;32612 -1;32876 -1;27963 -1;30018 -1;33428 -1;34066 -1;29725 -1;37284 -1;39149 -1;39474 -1;35718 -1;37636 -1;39914 -1;40048 -1;33319 -1;40966 -1;41123 -1;41203 -1;41132 -1;41227 -1;41910 -1;41946 -1;36144 -1;42076 -1;42094 -1;42198 -1;42122 -1;42206 -1;42261 -1;42321 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10327 B12288.220;26104 B12288.225;28566 B12288.176;32612 B12288.200;32876 B12288.177;27963 B12288.223;30018 B12288.178;33428 B12288.201;34066 B12288.179;29725 B12288.212;37284 B12288.180;39149 B12288.202;39474 B12288.181;35718 B12288.213;37636 B12288.182;39914 B12288.203;40048 B12288.183;33319 B12288.218;40966 B12288.184;41123 B12288.239;41203 B12288.185;41132 B12288.224;41227 B12288.186;41910 B12288.221;41946 B12288.187;36144 B12288.214;42076 B12288.188;42094 B12288.206;42198 B12288.189;42122 B12288.215;42206 B12288.190;42261 B12288.207;42321 B12288.191"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10333 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-901089) 16777216, degreeTerms% "10333 1;10339 -1;18720 -1;20475 -1;20485 -1;21286 -1;27316 -1;29373 -1;29383 -1;31910 -1;28539 -1;29995 -1;32858 -1;34044 -1;37266 -1;37627 -1;39463 -1;40034 -1;28564 -1;32875 -1;30017 -1;34065 -1;37286 -1;39475 -1;37637 -1;40049 -1;40965 -1;41204 -1;41226 -1;41947 -1;42077 -1;42199 -1;42207 -1;42322 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10339 B12288.220;18720 B12288.160;20475 B12288.161;20485 B12288.162;21286 B12288.163;27316 B12288.164;29373 B12288.165;29383 B12288.166;31910 B12288.167;28539 B12288.168;29995 B12288.169;32858 B12288.170;34044 B12288.171;37266 B12288.172;37627 B12288.173;39463 B12288.174;40034 B12288.175;28564 B12288.176;32875 B12288.177;30017 B12288.178;34065 B12288.179;37286 B12288.180;39475 B12288.181;37637 B12288.182;40049 B12288.183;40965 B12288.184;41204 B12288.185;41226 B12288.186;41947 B12288.187;42077 B12288.188;42199 B12288.189;42207 B12288.190;42322 B12288.191"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10333 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (44311) 8388608, degreeTerms% "10333 1;10338 -1;19118 -1;20475 -1;21120 -1;21286 -1;27842 -1;29373 -1;31743 -1;31910 -1;27946 -1;29995 -1;33405 -1;34044 -1;35696 -1;37627 -1;39905 -1;40034 -1;32610 -1;32875 -1;33426 -1;34065 -1;39150 -1;39475 -1;39915 -1;40049 -1;41123 -1;41204 -1;41910 -1;41947 -1;42125 -1;42199 -1;42262 -1;42322 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10338 B12288.220;19118 B12288.192;20475 B12288.161;21120 B12288.193;21286 B12288.163;27842 B12288.194;29373 B12288.165;31743 B12288.195;31910 B12288.167;27946 B12288.229;29995 B12288.169;33405 B12288.197;34044 B12288.171;35696 B12288.198;37627 B12288.173;39905 B12288.199;40034 B12288.175;32610 B12288.200;32875 B12288.177;33426 B12288.201;34065 B12288.179;39150 B12288.202;39475 B12288.181;39915 B12288.203;40049 B12288.183;41123 B12288.233;41204 B12288.185;41910 B12288.234;41947 B12288.187;42125 B12288.206;42199 B12288.189;42262 B12288.207;42322 B12288.191"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10333 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-739665) 67108864, degreeTerms% "10333 1;10337 -1;19139 -1;20485 -1;21120 -1;21286 -1;27861 -1;29383 -1;31743 -1;31910 -1;32592 -1;32858 -1;33405 -1;34044 -1;39138 -1;39463 -1;39905 -1;40034 -1;27959 -1;30017 -1;33426 -1;34065 -1;35724 -1;37637 -1;39915 -1;40049 -1;41131 -1;41226 -1;41910 -1;41947 -1;42129 -1;42207 -1;42262 -1;42322 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10337 B12288.220;19139 B12288.222;20485 B12288.162;21120 B12288.193;21286 B12288.163;27861 B12288.209;29383 B12288.166;31743 B12288.195;31910 B12288.167;32592 B12288.217;32858 B12288.170;33405 B12288.197;34044 B12288.171;39138 B12288.211;39463 B12288.174;39905 B12288.199;40034 B12288.175;27959 B12288.240;30017 B12288.178;33426 B12288.201;34065 B12288.179;35724 B12288.213;37637 B12288.182;39915 B12288.203;40049 B12288.183;41131 B12288.230;41226 B12288.186;41910 B12288.234;41947 B12288.187;42129 B12288.236;42207 B12288.190;42262 B12288.207;42322 B12288.191"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10333 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-10795413) 67108864, degreeTerms% "10333 1;10336 -1;25662 -1;27316 -1;27842 -1;29373 -1;27861 -1;29383 -1;31743 -1;31910 -1;29736 -1;37266 -1;35696 -1;37627 -1;39138 -1;39463 -1;39905 -1;40034 -1;29743 -1;37286 -1;39150 -1;39475 -1;35724 -1;37637 -1;39915 -1;40049 -1;36157 -1;42077 -1;42125 -1;42199 -1;42129 -1;42207 -1;42262 -1;42322 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10336 B12288.220;25662 B12288.208;27316 B12288.164;27842 B12288.194;29373 B12288.165;27861 B12288.209;29383 B12288.166;31743 B12288.195;31910 B12288.167;29736 B12288.210;37266 B12288.172;35696 B12288.198;37627 B12288.173;39138 B12288.211;39463 B12288.174;39905 B12288.199;40034 B12288.175;29743 B12288.212;37286 B12288.180;39150 B12288.202;39475 B12288.181;35724 B12288.213;37637 B12288.182;39915 B12288.203;40049 B12288.183;36157 B12288.231;42077 B12288.188;42125 B12288.206;42199 B12288.189;42129 B12288.236;42207 B12288.190;42262 B12288.207;42322 B12288.191"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10333 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (2159177) 33554432, degreeTerms% "10333 1;10335 -1;26065 -1;28539 -1;27946 -1;29995 -1;32592 -1;32858 -1;33405 -1;34044 -1;29736 -1;37266 -1;35696 -1;37627 -1;39138 -1;39463 -1;39905 -1;40034 -1;33309 -1;40965 -1;41123 -1;41204 -1;41131 -1;41226 -1;41910 -1;41947 -1;36157 -1;42077 -1;42125 -1;42199 -1;42129 -1;42207 -1;42262 -1;42322 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10335 B12288.220;26065 B12288.216;28539 B12288.168;27946 B12288.229;29995 B12288.169;32592 B12288.217;32858 B12288.170;33405 B12288.197;34044 B12288.171;29736 B12288.210;37266 B12288.172;35696 B12288.198;37627 B12288.173;39138 B12288.211;39463 B12288.174;39905 B12288.199;40034 B12288.175;33309 B12288.232;40965 B12288.184;41123 B12288.233;41204 B12288.185;41131 B12288.230;41226 B12288.186;41910 B12288.234;41947 B12288.187;36157 B12288.231;42077 B12288.188;42125 B12288.206;42199 B12288.189;42129 B12288.236;42207 B12288.190;42262 B12288.207;42322 B12288.191"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10333 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (8231) 33554432, degreeTerms% "10333 1;10334 -1;26077 -1;28564 -1;32610 -1;32875 -1;27959 -1;30017 -1;33426 -1;34065 -1;29743 -1;37286 -1;39150 -1;39475 -1;35724 -1;37637 -1;39915 -1;40049 -1;33309 -1;40965 -1;41123 -1;41204 -1;41131 -1;41226 -1;41910 -1;41947 -1;36157 -1;42077 -1;42125 -1;42199 -1;42129 -1;42207 -1;42262 -1;42322 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10334 B12288.220;26077 B12288.225;28564 B12288.176;32610 B12288.200;32875 B12288.177;27959 B12288.240;30017 B12288.178;33426 B12288.201;34065 B12288.179;29743 B12288.212;37286 B12288.180;39150 B12288.202;39475 B12288.181;35724 B12288.213;37637 B12288.182;39915 B12288.203;40049 B12288.183;33309 B12288.232;40965 B12288.184;41123 B12288.233;41204 B12288.185;41131 B12288.230;41226 B12288.186;41910 B12288.234;41947 B12288.187;36157 B12288.231;42077 B12288.188;42125 B12288.206;42199 B12288.189;42129 B12288.236;42207 B12288.190;42262 B12288.207;42322 B12288.191"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10340 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1262947) 16777216, degreeTerms% "10340 1;10346 -1;18721 -1;20476 -1;20481 -1;21287 -1;27313 -1;29374 -1;29379 -1;31911 -1;28542 -1;29997 -1;32861 -1;34047 -1;37267 -1;37630 -1;39465 -1;40038 -1;28562 -1;32873 -1;30004 -1;34062 -1;37281 -1;39471 -1;37609 -1;40043 -1;40968 -1;41208 -1;41222 -1;41948 -1;42078 -1;42200 -1;42204 -1;42323 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10346 B12288.220;18721 B12288.160;20476 B12288.161;20481 B12288.162;21287 B12288.163;27313 B12288.164;29374 B12288.165;29379 B12288.166;31911 B12288.167;28542 B12288.168;29997 B12288.169;32861 B12288.170;34047 B12288.171;37267 B12288.172;37630 B12288.173;39465 B12288.174;40038 B12288.175;28562 B12288.176;32873 B12288.177;30004 B12288.227;34062 B12288.179;37281 B12288.180;39471 B12288.181;37609 B12288.238;40043 B12288.183;40968 B12288.184;41208 B12288.185;41222 B12288.186;41948 B12288.187;42078 B12288.188;42200 B12288.189;42204 B12288.190;42323 B12288.191"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10340 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (7562551) 67108864, degreeTerms% "10340 1;10345 -1;19135 -1;20476 -1;21114 -1;21287 -1;27855 -1;29374 -1;31744 -1;31911 -1;27955 -1;29997 -1;33417 -1;34047 -1;35715 -1;37630 -1;39907 -1;40038 -1;32608 -1;32873 -1;33399 -1;34062 -1;39146 -1;39471 -1;39911 -1;40043 -1;41124 -1;41208 -1;41913 -1;41948 -1;42117 -1;42200 -1;42263 -1;42323 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10345 B12288.220;19135 B12288.192;20476 B12288.161;21114 B12288.241;21287 B12288.163;27855 B12288.194;29374 B12288.165;31744 B12288.195;31911 B12288.167;27955 B12288.196;29997 B12288.169;33417 B12288.197;34047 B12288.171;35715 B12288.198;37630 B12288.173;39907 B12288.199;40038 B12288.175;32608 B12288.200;32873 B12288.177;33399 B12288.201;34062 B12288.179;39146 B12288.202;39471 B12288.181;39911 B12288.203;40043 B12288.183;41124 B12288.239;41208 B12288.185;41913 B12288.234;41948 B12288.187;42117 B12288.206;42200 B12288.189;42263 B12288.207;42323 B12288.191"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10340 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1037565) 67108864, degreeTerms% "10340 1;10344 -1;19112 -1;20481 -1;21114 -1;21287 -1;27819 -1;29379 -1;31744 -1;31911 -1;32595 -1;32861 -1;33417 -1;34047 -1;39140 -1;39465 -1;39907 -1;40038 -1;27942 -1;30004 -1;33399 -1;34062 -1;35691 -1;37609 -1;39911 -1;40043 -1;41130 -1;41222 -1;41913 -1;41948 -1;42100 -1;42204 -1;42263 -1;42323 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10344 B12288.220;19112 B12288.222;20481 B12288.162;21114 B12288.241;21287 B12288.163;27819 B12288.209;29379 B12288.166;31744 B12288.195;31911 B12288.167;32595 B12288.217;32861 B12288.170;33417 B12288.197;34047 B12288.171;39140 B12288.211;39465 B12288.174;39907 B12288.199;40038 B12288.175;27942 B12288.240;30004 B12288.227;33399 B12288.201;34062 B12288.179;35691 B12288.213;37609 B12288.238;39911 B12288.203;40043 B12288.183;41130 B12288.224;41222 B12288.186;41913 B12288.234;41948 B12288.187;42100 B12288.215;42204 B12288.190;42263 B12288.207;42323 B12288.191"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10340 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3567029) 33554432, degreeTerms% "10340 1;10343 -1;25651 -1;27313 -1;27855 -1;29374 -1;27819 -1;29379 -1;31744 -1;31911 -1;29720 -1;37267 -1;35715 -1;37630 -1;39140 -1;39465 -1;39907 -1;40038 -1;29708 -1;37281 -1;39146 -1;39471 -1;35691 -1;37609 -1;39911 -1;40043 -1;36146 -1;42078 -1;42117 -1;42200 -1;42100 -1;42204 -1;42263 -1;42323 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10343 B12288.220;25651 B12288.242;27313 B12288.164;27855 B12288.194;29374 B12288.165;27819 B12288.209;29379 B12288.166;31744 B12288.195;31911 B12288.167;29720 B12288.210;37267 B12288.172;35715 B12288.198;37630 B12288.173;39140 B12288.211;39465 B12288.174;39907 B12288.199;40038 B12288.175;29708 B12288.212;37281 B12288.180;39146 B12288.202;39471 B12288.181;35691 B12288.213;37609 B12288.238;39911 B12288.203;40043 B12288.183;36146 B12288.231;42078 B12288.188;42117 B12288.206;42200 B12288.189;42100 B12288.215;42204 B12288.190;42263 B12288.207;42323 B12288.191"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10340 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (825581) 67108864, degreeTerms% "10340 1;10342 -1;26068 -1;28542 -1;27955 -1;29997 -1;32595 -1;32861 -1;33417 -1;34047 -1;29720 -1;37267 -1;35715 -1;37630 -1;39140 -1;39465 -1;39907 -1;40038 -1;33320 -1;40968 -1;41124 -1;41208 -1;41130 -1;41222 -1;41913 -1;41948 -1;36146 -1;42078 -1;42117 -1;42200 -1;42100 -1;42204 -1;42263 -1;42323 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10342 B12288.220;26068 B12288.216;28542 B12288.168;27955 B12288.196;29997 B12288.169;32595 B12288.217;32861 B12288.170;33417 B12288.197;34047 B12288.171;29720 B12288.210;37267 B12288.172;35715 B12288.198;37630 B12288.173;39140 B12288.211;39465 B12288.174;39907 B12288.199;40038 B12288.175;33320 B12288.218;40968 B12288.184;41124 B12288.239;41208 B12288.185;41130 B12288.224;41222 B12288.186;41913 B12288.234;41948 B12288.187;36146 B12288.231;42078 B12288.188;42117 B12288.206;42200 B12288.189;42100 B12288.215;42204 B12288.190;42263 B12288.207;42323 B12288.191"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10340 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2526041) 33554432, degreeTerms% "10340 1;10341 -1;26090 -1;28562 -1;32608 -1;32873 -1;27942 -1;30004 -1;33399 -1;34062 -1;29708 -1;37281 -1;39146 -1;39471 -1;35691 -1;37609 -1;39911 -1;40043 -1;33320 -1;40968 -1;41124 -1;41208 -1;41130 -1;41222 -1;41913 -1;41948 -1;36146 -1;42078 -1;42117 -1;42200 -1;42100 -1;42204 -1;42263 -1;42323 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10341 B12288.220;26090 B12288.225;28562 B12288.176;32608 B12288.200;32873 B12288.177;27942 B12288.240;30004 B12288.227;33399 B12288.201;34062 B12288.179;29708 B12288.212;37281 B12288.180;39146 B12288.202;39471 B12288.181;35691 B12288.213;37609 B12288.238;39911 B12288.203;40043 B12288.183;33320 B12288.218;40968 B12288.184;41124 B12288.239;41208 B12288.185;41130 B12288.224;41222 B12288.186;41913 B12288.234;41948 B12288.187;36146 B12288.231;42078 B12288.188;42117 B12288.206;42200 B12288.189;42100 B12288.215;42204 B12288.190;42263 B12288.207;42323 B12288.191"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10347 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-232135) 4194304, degreeTerms% "10347 1;10353 -1;18722 -1;20477 -1;20482 -1;21288 -1;27317 -1;29375 -1;29381 -1;31912 -1;28540 -1;29996 -1;32859 -1;34046 -1;37269 -1;37631 -1;39466 -1;40039 -1;28563 -1;32874 -1;30016 -1;34063 -1;37283 -1;39472 -1;37633 -1;40044 -1;40967 -1;41207 -1;41223 -1;41949 -1;42079 -1;42201 -1;42205 -1;42324 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10353 B12288.220;18722 B12288.160;20477 B12288.161;20482 B12288.162;21288 B12288.163;27317 B12288.164;29375 B12288.165;29381 B12288.166;31912 B12288.167;28540 B12288.168;29996 B12288.169;32859 B12288.170;34046 B12288.171;37269 B12288.172;37631 B12288.173;39466 B12288.174;40039 B12288.175;28563 B12288.176;32874 B12288.177;30016 B12288.178;34063 B12288.179;37283 B12288.180;39472 B12288.181;37633 B12288.182;40044 B12288.183;40967 B12288.184;41207 B12288.185;41223 B12288.186;41949 B12288.187;42079 B12288.188;42201 B12288.189;42205 B12288.190;42324 B12288.191"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12416
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12432

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10347 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1137421) 67108864, degreeTerms% "10347 1;10352 -1;19136 -1;20477 -1;21121 -1;21288 -1;27857 -1;29375 -1;31746 -1;31912 -1;27953 -1;29996 -1;33415 -1;34046 -1;35720 -1;37631 -1;39908 -1;40039 -1;32609 -1;32874 -1;33407 -1;34063 -1;39147 -1;39472 -1;39912 -1;40044 -1;41122 -1;41207 -1;41912 -1;41949 -1;42124 -1;42201 -1;42264 -1;42324 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10352 B12288.220;19136 B12288.192;20477 B12288.161;21121 B12288.241;21288 B12288.163;27857 B12288.194;29375 B12288.165;31746 B12288.195;31912 B12288.167;27953 B12288.229;29996 B12288.169;33415 B12288.197;34046 B12288.171;35720 B12288.198;37631 B12288.173;39908 B12288.199;40039 B12288.175;32609 B12288.200;32874 B12288.177;33407 B12288.201;34063 B12288.179;39147 B12288.202;39472 B12288.181;39912 B12288.203;40044 B12288.183;41122 B12288.233;41207 B12288.185;41912 B12288.234;41949 B12288.187;42124 B12288.206;42201 B12288.189;42264 B12288.207;42324 B12288.191"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10347 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2873163) 67108864, degreeTerms% "10347 1;10351 -1;19119 -1;20482 -1;21121 -1;21288 -1;27843 -1;29381 -1;31746 -1;31912 -1;32593 -1;32859 -1;33415 -1;34046 -1;39141 -1;39466 -1;39908 -1;40039 -1;27950 -1;30016 -1;33407 -1;34063 -1;35698 -1;37633 -1;39912 -1;40044 -1;41129 -1;41223 -1;41912 -1;41949 -1;42128 -1;42205 -1;42264 -1;42324 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10351 B12288.220;19119 B12288.222;20482 B12288.162;21121 B12288.241;21288 B12288.163;27843 B12288.209;29381 B12288.166;31746 B12288.195;31912 B12288.167;32593 B12288.217;32859 B12288.170;33415 B12288.197;34046 B12288.171;39141 B12288.211;39466 B12288.174;39908 B12288.199;40039 B12288.175;27950 B12288.240;30016 B12288.178;33407 B12288.201;34063 B12288.179;35698 B12288.213;37633 B12288.182;39912 B12288.203;40044 B12288.183;41129 B12288.224;41223 B12288.186;41912 B12288.234;41949 B12288.187;42128 B12288.236;42205 B12288.190;42264 B12288.207;42324 B12288.191"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10347 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-4427837) 33554432, degreeTerms% "10347 1;10350 -1;25663 -1;27317 -1;27857 -1;29375 -1;27843 -1;29381 -1;31746 -1;31912 -1;29734 -1;37269 -1;35720 -1;37631 -1;39141 -1;39466 -1;39908 -1;40039 -1;29750 -1;37283 -1;39147 -1;39472 -1;35698 -1;37633 -1;39912 -1;40044 -1;36155 -1;42079 -1;42124 -1;42201 -1;42128 -1;42205 -1;42264 -1;42324 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10350 B12288.220;25663 B12288.208;27317 B12288.164;27857 B12288.194;29375 B12288.165;27843 B12288.209;29381 B12288.166;31746 B12288.195;31912 B12288.167;29734 B12288.210;37269 B12288.172;35720 B12288.198;37631 B12288.173;39141 B12288.211;39466 B12288.174;39908 B12288.199;40039 B12288.175;29750 B12288.212;37283 B12288.180;39147 B12288.202;39472 B12288.181;35698 B12288.213;37633 B12288.182;39912 B12288.203;40044 B12288.183;36155 B12288.214;42079 B12288.188;42124 B12288.206;42201 B12288.189;42128 B12288.236;42205 B12288.190;42264 B12288.207;42324 B12288.191"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10347 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (2552231) 67108864, degreeTerms% "10347 1;10349 -1;26062 -1;28540 -1;27953 -1;29996 -1;32593 -1;32859 -1;33415 -1;34046 -1;29734 -1;37269 -1;35720 -1;37631 -1;39141 -1;39466 -1;39908 -1;40039 -1;33306 -1;40967 -1;41122 -1;41207 -1;41129 -1;41223 -1;41912 -1;41949 -1;36155 -1;42079 -1;42124 -1;42201 -1;42128 -1;42205 -1;42264 -1;42324 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10349 B12288.220;26062 B12288.216;28540 B12288.168;27953 B12288.229;29996 B12288.169;32593 B12288.217;32859 B12288.170;33415 B12288.197;34046 B12288.171;29734 B12288.210;37269 B12288.172;35720 B12288.198;37631 B12288.173;39141 B12288.211;39466 B12288.174;39908 B12288.199;40039 B12288.175;33306 B12288.218;40967 B12288.184;41122 B12288.233;41207 B12288.185;41129 B12288.224;41223 B12288.186;41912 B12288.234;41949 B12288.187;36155 B12288.214;42079 B12288.188;42124 B12288.206;42201 B12288.189;42128 B12288.236;42205 B12288.190;42264 B12288.207;42324 B12288.191"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10347 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (2158053) 67108864, degreeTerms% "10347 1;10348 -1;26095 -1;28563 -1;32609 -1;32874 -1;27950 -1;30016 -1;33407 -1;34063 -1;29750 -1;37283 -1;39147 -1;39472 -1;35698 -1;37633 -1;39912 -1;40044 -1;33306 -1;40967 -1;41122 -1;41207 -1;41129 -1;41223 -1;41912 -1;41949 -1;36155 -1;42079 -1;42124 -1;42201 -1;42128 -1;42205 -1;42264 -1;42324 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10348 B12288.220;26095 B12288.225;28563 B12288.176;32609 B12288.200;32874 B12288.177;27950 B12288.240;30016 B12288.178;33407 B12288.201;34063 B12288.179;29750 B12288.212;37283 B12288.180;39147 B12288.202;39472 B12288.181;35698 B12288.213;37633 B12288.182;39912 B12288.203;40044 B12288.183;33306 B12288.218;40967 B12288.184;41122 B12288.233;41207 B12288.185;41129 B12288.224;41223 B12288.186;41912 B12288.234;41949 B12288.187;36155 B12288.214;42079 B12288.188;42124 B12288.206;42201 B12288.189;42128 B12288.236;42205 B12288.190;42264 B12288.207;42324 B12288.191"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10354 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1399135) 67108864, degreeTerms% "10354 1;10358 -1;18727 -1;20486 -2;21289 -1;27332 -1;29385 -2;31914 -1;28567 -2;29988 -2;32878 -2;34068 -2;37295 -2;37624 -2;39478 -2;40059 -2;40976 -1;41236 -2;41966 -1;42080 -1;42208 -2;42325 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10358 B12288.159;18727 B12288.160;20486 B12288.161;20486 B12288.162;21289 B12288.163;27332 B12288.164;29385 B12288.165;29385 B12288.166;31914 B12288.167;28567 B12288.168;29988 B12288.226;32878 B12288.170;34068 B12288.171;37295 B12288.172;37624 B12288.228;39478 B12288.174;40059 B12288.175;28567 B12288.176;32878 B12288.177;29988 B12288.227;34068 B12288.179;37295 B12288.180;39478 B12288.181;37624 B12288.238;40059 B12288.183;40976 B12288.184;41236 B12288.185;41236 B12288.186;41966 B12288.187;42080 B12288.188;42208 B12288.189;42208 B12288.190;42325 B12288.191"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10354 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-150749) 67108864, degreeTerms% "10354 1;10357 -1;19098 -1;20486 -1;21100 -1;21289 -1;27823 -1;29385 -1;31748 -1;31914 -1;27934 -1;29988 -1;33374 -2;34068 -2;35699 -1;37624 -1;39916 -2;40059 -2;32614 -1;32878 -1;39153 -1;39478 -1;41135 -1;41236 -1;41914 -1;41966 -1;42130 -1;42208 -1;42265 -1;42325 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10357 B12288.159;19098 B12288.192;20486 B12288.161;21100 B12288.193;21289 B12288.163;27823 B12288.194;29385 B12288.165;31748 B12288.195;31914 B12288.167;27934 B12288.196;29988 B12288.226;33374 B12288.197;34068 B12288.171;35699 B12288.198;37624 B12288.228;39916 B12288.199;40059 B12288.175;32614 B12288.200;32878 B12288.177;33374 B12288.201;34068 B12288.179;39153 B12288.202;39478 B12288.181;39916 B12288.203;40059 B12288.183;41135 B12288.237;41236 B12288.185;41914 B12288.234;41966 B12288.187;42130 B12288.235;42208 B12288.189;42265 B12288.207;42325 B12288.191"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10354 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-150749) 67108864, degreeTerms% "10354 1;10357 -1;19098 -1;20486 -1;21100 -1;21289 -1;27823 -1;29385 -1;31748 -1;31914 -1;32614 -1;32878 -1;33374 -2;34068 -2;39153 -1;39478 -1;39916 -2;40059 -2;27934 -1;29988 -1;35699 -1;37624 -1;41135 -1;41236 -1;41914 -1;41966 -1;42130 -1;42208 -1;42265 -1;42325 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10357 B12288.159;19098 B12288.192;20486 B12288.161;21100 B12288.193;21289 B12288.163;27823 B12288.194;29385 B12288.165;31748 B12288.195;31914 B12288.167;27934 B12288.196;29988 B12288.226;33374 B12288.197;34068 B12288.171;35699 B12288.198;37624 B12288.228;39916 B12288.199;40059 B12288.175;32614 B12288.200;32878 B12288.177;33374 B12288.201;34068 B12288.179;39153 B12288.202;39478 B12288.181;39916 B12288.203;40059 B12288.183;41135 B12288.237;41236 B12288.185;41914 B12288.234;41966 B12288.187;42130 B12288.235;42208 B12288.189;42265 B12288.207;42325 B12288.191"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10354 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-979) 65536, degreeTerms% "10354 1;10356 -1;25664 -1;27332 -1;27823 -2;29385 -2;31748 -1;31914 -1;29751 -2;37295 -2;35699 -2;37624 -2;39153 -2;39478 -2;39916 -2;40059 -2;36164 -1;42080 -1;42130 -2;42208 -2;42265 -1;42325 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10356 B12288.159;25664 B12288.208;27332 B12288.164;27823 B12288.194;29385 B12288.165;27823 B12288.209;29385 B12288.166;31748 B12288.195;31914 B12288.167;29751 B12288.210;37295 B12288.172;35699 B12288.198;37624 B12288.228;39153 B12288.211;39478 B12288.174;39916 B12288.199;40059 B12288.175;29751 B12288.212;37295 B12288.180;39153 B12288.202;39478 B12288.181;35699 B12288.213;37624 B12288.238;39916 B12288.203;40059 B12288.183;36164 B12288.214;42080 B12288.188;42130 B12288.235;42208 B12288.189;42130 B12288.236;42208 B12288.190;42265 B12288.207;42325 B12288.191"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10354 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (669877) 33554432, degreeTerms% "10354 1;10355 -1;26096 -1;28567 -1;27934 -1;29988 -1;32614 -1;32878 -1;33374 -1;34068 -1;29751 -1;37295 -1;35699 -1;37624 -1;39153 -1;39478 -1;39916 -1;40059 -1;33335 -1;40976 -1;41135 -2;41236 -2;41914 -1;41966 -1;36164 -1;42080 -1;42130 -2;42208 -2;42265 -1;42325 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10355 B12288.159;26096 B12288.216;28567 B12288.168;27934 B12288.196;29988 B12288.226;32614 B12288.217;32878 B12288.170;33374 B12288.197;34068 B12288.171;29751 B12288.210;37295 B12288.172;35699 B12288.198;37624 B12288.228;39153 B12288.211;39478 B12288.174;39916 B12288.199;40059 B12288.175;33335 B12288.218;40976 B12288.184;41135 B12288.237;41236 B12288.185;41135 B12288.224;41236 B12288.186;41914 B12288.234;41966 B12288.187;36164 B12288.214;42080 B12288.188;42130 B12288.235;42208 B12288.189;42130 B12288.236;42208 B12288.190;42265 B12288.207;42325 B12288.191"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10354 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (669877) 33554432, degreeTerms% "10354 1;10355 -1;26096 -1;28567 -1;32614 -1;32878 -1;27934 -1;29988 -1;33374 -1;34068 -1;29751 -1;37295 -1;39153 -1;39478 -1;35699 -1;37624 -1;39916 -1;40059 -1;33335 -1;40976 -1;41135 -2;41236 -2;41914 -1;41966 -1;36164 -1;42080 -1;42130 -2;42208 -2;42265 -1;42325 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10355 B12288.159;26096 B12288.216;28567 B12288.168;27934 B12288.196;29988 B12288.226;32614 B12288.217;32878 B12288.170;33374 B12288.197;34068 B12288.171;29751 B12288.210;37295 B12288.172;35699 B12288.198;37624 B12288.228;39153 B12288.211;39478 B12288.174;39916 B12288.199;40059 B12288.175;33335 B12288.218;40976 B12288.184;41135 B12288.237;41236 B12288.185;41135 B12288.224;41236 B12288.186;41914 B12288.234;41966 B12288.187;36164 B12288.214;42080 B12288.188;42130 B12288.235;42208 B12288.189;42130 B12288.236;42208 B12288.190;42265 B12288.207;42325 B12288.191"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10359 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (557457) 33554432, degreeTerms% "10359 1;10365 -1;18728 -1;20487 -1;20489 -1;21290 -1;27326 -1;29386 -1;29389 -1;31915 -1;28568 -1;29989 -1;32879 -1;34070 -1;37289 -1;37604 -1;39479 -1;40060 -1;28572 -1;32882 -1;29998 -1;34074 -1;37297 -1;39482 -1;37629 -1;40065 -1;40978 -1;41237 -1;41242 -1;41967 -1;42081 -1;42209 -1;42211 -1;42326 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10365 B12288.220;18728 B12288.160;20487 B12288.161;20489 B12288.162;21290 B12288.163;27326 B12288.164;29386 B12288.165;29389 B12288.166;31915 B12288.167;28568 B12288.168;29989 B12288.226;32879 B12288.170;34070 B12288.171;37289 B12288.172;37604 B12288.228;39479 B12288.174;40060 B12288.175;28572 B12288.176;32882 B12288.177;29998 B12288.227;34074 B12288.179;37297 B12288.180;39482 B12288.181;37629 B12288.238;40065 B12288.183;40978 B12288.184;41237 B12288.185;41242 B12288.186;41967 B12288.187;42081 B12288.188;42209 B12288.189;42211 B12288.190;42326 B12288.191"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10359 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-192947) 33554432, degreeTerms% "10359 1;10364 -1;19099 -1;20487 -1;21101 -1;21290 -1;27814 -1;29386 -1;31749 -1;31915 -1;27935 -1;29989 -1;33376 -1;34070 -1;35686 -1;37604 -1;39918 -1;40060 -1;32619 -1;32882 -1;33383 -1;34074 -1;39157 -1;39482 -1;39921 -1;40065 -1;41138 -1;41237 -1;41917 -1;41967 -1;42098 -1;42209 -1;42266 -1;42326 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10364 B12288.220;19099 B12288.192;20487 B12288.161;21101 B12288.193;21290 B12288.163;27814 B12288.194;29386 B12288.165;31749 B12288.195;31915 B12288.167;27935 B12288.196;29989 B12288.226;33376 B12288.197;34070 B12288.171;35686 B12288.198;37604 B12288.228;39918 B12288.199;40060 B12288.175;32619 B12288.200;32882 B12288.177;33383 B12288.201;34074 B12288.179;39157 B12288.202;39482 B12288.181;39921 B12288.203;40065 B12288.183;41138 B12288.239;41237 B12288.185;41917 B12288.234;41967 B12288.187;42098 B12288.206;42209 B12288.189;42266 B12288.207;42326 B12288.191"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10359 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-4805247) 67108864, degreeTerms% "10359 1;10363 -1;19105 -1;20489 -1;21101 -1;21290 -1;27829 -1;29389 -1;31749 -1;31915 -1;32615 -1;32879 -1;33376 -1;34070 -1;39154 -1;39479 -1;39918 -1;40060 -1;27943 -1;29998 -1;33383 -1;34074 -1;35702 -1;37629 -1;39921 -1;40065 -1;41139 -1;41242 -1;41917 -1;41967 -1;42120 -1;42211 -1;42266 -1;42326 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10363 B12288.220;19105 B12288.222;20489 B12288.162;21101 B12288.193;21290 B12288.163;27829 B12288.209;29389 B12288.166;31749 B12288.195;31915 B12288.167;32615 B12288.217;32879 B12288.170;33376 B12288.197;34070 B12288.171;39154 B12288.211;39479 B12288.174;39918 B12288.199;40060 B12288.175;27943 B12288.223;29998 B12288.227;33383 B12288.201;34074 B12288.179;35702 B12288.213;37629 B12288.238;39921 B12288.203;40065 B12288.183;41139 B12288.224;41242 B12288.186;41917 B12288.234;41967 B12288.187;42120 B12288.215;42211 B12288.190;42266 B12288.207;42326 B12288.191"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10359 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3796119) 67108864, degreeTerms% "10359 1;10362 -1;25652 -1;27326 -1;27814 -1;29386 -1;27829 -1;29389 -1;31749 -1;31915 -1;29707 -1;37289 -1;35686 -1;37604 -1;39154 -1;39479 -1;39918 -1;40060 -1;29724 -1;37297 -1;39157 -1;39482 -1;35702 -1;37629 -1;39921 -1;40065 -1;36147 -1;42081 -1;42098 -1;42209 -1;42120 -1;42211 -1;42266 -1;42326 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10362 B12288.220;25652 B12288.208;27326 B12288.164;27814 B12288.194;29386 B12288.165;27829 B12288.209;29389 B12288.166;31749 B12288.195;31915 B12288.167;29707 B12288.210;37289 B12288.172;35686 B12288.198;37604 B12288.228;39154 B12288.211;39479 B12288.174;39918 B12288.199;40060 B12288.175;29724 B12288.212;37297 B12288.180;39157 B12288.202;39482 B12288.181;35702 B12288.213;37629 B12288.238;39921 B12288.203;40065 B12288.183;36147 B12288.214;42081 B12288.188;42098 B12288.206;42209 B12288.189;42120 B12288.215;42211 B12288.190;42266 B12288.207;42326 B12288.191"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10359 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (5312777) 67108864, degreeTerms% "10359 1;10361 -1;26087 -1;28568 -1;27935 -1;29989 -1;32615 -1;32879 -1;33376 -1;34070 -1;29707 -1;37289 -1;35686 -1;37604 -1;39154 -1;39479 -1;39918 -1;40060 -1;33332 -1;40978 -1;41138 -1;41237 -1;41139 -1;41242 -1;41917 -1;41967 -1;36147 -1;42081 -1;42098 -1;42209 -1;42120 -1;42211 -1;42266 -1;42326 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10361 B12288.220;26087 B12288.216;28568 B12288.168;27935 B12288.196;29989 B12288.226;32615 B12288.217;32879 B12288.170;33376 B12288.197;34070 B12288.171;29707 B12288.210;37289 B12288.172;35686 B12288.198;37604 B12288.228;39154 B12288.211;39479 B12288.174;39918 B12288.199;40060 B12288.175;33332 B12288.218;40978 B12288.184;41138 B12288.239;41237 B12288.185;41139 B12288.224;41242 B12288.186;41917 B12288.234;41967 B12288.187;36147 B12288.214;42081 B12288.188;42098 B12288.206;42209 B12288.189;42120 B12288.215;42211 B12288.190;42266 B12288.207;42326 B12288.191"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12432
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12448

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10359 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (433589) 67108864, degreeTerms% "10359 1;10360 -1;26098 -1;28572 -1;32619 -1;32882 -1;27943 -1;29998 -1;33383 -1;34074 -1;29724 -1;37297 -1;39157 -1;39482 -1;35702 -1;37629 -1;39921 -1;40065 -1;33332 -1;40978 -1;41138 -1;41237 -1;41139 -1;41242 -1;41917 -1;41967 -1;36147 -1;42081 -1;42098 -1;42209 -1;42120 -1;42211 -1;42266 -1;42326 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10360 B12288.220;26098 B12288.225;28572 B12288.176;32619 B12288.200;32882 B12288.177;27943 B12288.223;29998 B12288.227;33383 B12288.201;34074 B12288.179;29724 B12288.212;37297 B12288.180;39157 B12288.202;39482 B12288.181;35702 B12288.213;37629 B12288.238;39921 B12288.203;40065 B12288.183;33332 B12288.218;40978 B12288.184;41138 B12288.239;41237 B12288.185;41139 B12288.224;41242 B12288.186;41917 B12288.234;41967 B12288.187;36147 B12288.214;42081 B12288.188;42098 B12288.206;42209 B12288.189;42120 B12288.215;42211 B12288.190;42266 B12288.207;42326 B12288.191"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10366 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-969077) 67108864, degreeTerms% "10366 1;10372 -1;18729 -1;20488 -1;20490 -1;21291 -1;27333 -1;29388 -1;29390 -1;31916 -1;28569 -1;29991 -1;32880 -1;34071 -1;37296 -1;37625 -1;39480 -1;40061 -1;28570 -1;32881 -1;29996 -1;34073 -1;37299 -1;39483 -1;37631 -1;40066 -1;40977 -1;41238 -1;41241 -1;41968 -1;42082 -1;42210 -1;42212 -1;42327 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10372 B12288.220;18729 B12288.160;20488 B12288.161;20490 B12288.162;21291 B12288.163;27333 B12288.164;29388 B12288.165;29390 B12288.166;31916 B12288.167;28569 B12288.168;29991 B12288.226;32880 B12288.170;34071 B12288.171;37296 B12288.172;37625 B12288.228;39480 B12288.174;40061 B12288.175;28570 B12288.176;32881 B12288.177;29996 B12288.227;34073 B12288.179;37299 B12288.180;39483 B12288.181;37631 B12288.238;40066 B12288.183;40977 B12288.184;41238 B12288.185;41241 B12288.186;41968 B12288.187;42082 B12288.188;42210 B12288.189;42212 B12288.190;42327 B12288.191"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10366 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2358099) 67108864, degreeTerms% "10366 1;10371 -1;19100 -1;20488 -1;21102 -1;21291 -1;27825 -1;29388 -1;31751 -1;31916 -1;27937 -1;29991 -1;33377 -1;34071 -1;35693 -1;37625 -1;39919 -1;40061 -1;32617 -1;32881 -1;33381 -1;34073 -1;39158 -1;39483 -1;39922 -1;40066 -1;41137 -1;41238 -1;41916 -1;41968 -1;42131 -1;42210 -1;42267 -1;42327 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10371 B12288.220;19100 B12288.192;20488 B12288.161;21102 B12288.193;21291 B12288.163;27825 B12288.194;29388 B12288.165;31751 B12288.195;31916 B12288.167;27937 B12288.196;29991 B12288.226;33377 B12288.197;34071 B12288.171;35693 B12288.198;37625 B12288.228;39919 B12288.199;40061 B12288.175;32617 B12288.200;32881 B12288.177;33381 B12288.201;34073 B12288.179;39158 B12288.202;39483 B12288.181;39922 B12288.203;40066 B12288.183;41137 B12288.233;41238 B12288.185;41916 B12288.234;41968 B12288.187;42131 B12288.235;42210 B12288.189;42267 B12288.207;42327 B12288.191"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10366 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1273569) 16777216, degreeTerms% "10366 1;10370 -1;19106 -1;20490 -1;21102 -1;21291 -1;27831 -1;29390 -1;31751 -1;31916 -1;32616 -1;32880 -1;33377 -1;34071 -1;39155 -1;39480 -1;39919 -1;40061 -1;27941 -1;29996 -1;33381 -1;34073 -1;35705 -1;37631 -1;39922 -1;40066 -1;41129 -1;41241 -1;41916 -1;41968 -1;42128 -1;42212 -1;42267 -1;42327 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10370 B12288.220;19106 B12288.222;20490 B12288.162;21102 B12288.193;21291 B12288.163;27831 B12288.209;29390 B12288.166;31751 B12288.195;31916 B12288.167;32616 B12288.217;32880 B12288.170;33377 B12288.197;34071 B12288.171;39155 B12288.211;39480 B12288.174;39919 B12288.199;40061 B12288.175;27941 B12288.223;29996 B12288.227;33381 B12288.201;34073 B12288.179;35705 B12288.213;37631 B12288.238;39922 B12288.203;40066 B12288.183;41129 B12288.230;41241 B12288.186;41916 B12288.234;41968 B12288.187;42128 B12288.215;42212 B12288.190;42267 B12288.207;42327 B12288.191"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10366 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3586739) 33554432, degreeTerms% "10366 1;10369 -1;25665 -1;27333 -1;27825 -1;29388 -1;27831 -1;29390 -1;31751 -1;31916 -1;29749 -1;37296 -1;35693 -1;37625 -1;39155 -1;39480 -1;39919 -1;40061 -1;29742 -1;37299 -1;39158 -1;39483 -1;35705 -1;37631 -1;39922 -1;40066 -1;36158 -1;42082 -1;42131 -1;42210 -1;42128 -1;42212 -1;42267 -1;42327 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10369 B12288.220;25665 B12288.208;27333 B12288.164;27825 B12288.194;29388 B12288.165;27831 B12288.209;29390 B12288.166;31751 B12288.195;31916 B12288.167;29749 B12288.210;37296 B12288.172;35693 B12288.198;37625 B12288.228;39155 B12288.211;39480 B12288.174;39919 B12288.199;40061 B12288.175;29742 B12288.212;37299 B12288.180;39158 B12288.202;39483 B12288.181;35705 B12288.213;37631 B12288.238;39922 B12288.203;40066 B12288.183;36158 B12288.231;42082 B12288.188;42131 B12288.235;42210 B12288.189;42128 B12288.215;42212 B12288.190;42267 B12288.207;42327 B12288.191"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10366 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (1828241) 67108864, degreeTerms% "10366 1;10368 -1;26092 -1;28569 -1;27937 -1;29991 -1;32616 -1;32880 -1;33377 -1;34071 -1;29749 -1;37296 -1;35693 -1;37625 -1;39155 -1;39480 -1;39919 -1;40061 -1;33314 -1;40977 -1;41137 -1;41238 -1;41129 -1;41241 -1;41916 -1;41968 -1;36158 -1;42082 -1;42131 -1;42210 -1;42128 -1;42212 -1;42267 -1;42327 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10368 B12288.220;26092 B12288.216;28569 B12288.168;27937 B12288.196;29991 B12288.226;32616 B12288.217;32880 B12288.170;33377 B12288.197;34071 B12288.171;29749 B12288.210;37296 B12288.172;35693 B12288.198;37625 B12288.228;39155 B12288.211;39480 B12288.174;39919 B12288.199;40061 B12288.175;33314 B12288.232;40977 B12288.184;41137 B12288.233;41238 B12288.185;41129 B12288.230;41241 B12288.186;41916 B12288.234;41968 B12288.187;36158 B12288.231;42082 B12288.188;42131 B12288.235;42210 B12288.189;42128 B12288.215;42212 B12288.190;42267 B12288.207;42327 B12288.191"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10366 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (2062665) 67108864, degreeTerms% "10366 1;10367 -1;26074 -1;28570 -1;32617 -1;32881 -1;27941 -1;29996 -1;33381 -1;34073 -1;29742 -1;37299 -1;39158 -1;39483 -1;35705 -1;37631 -1;39922 -1;40066 -1;33314 -1;40977 -1;41137 -1;41238 -1;41129 -1;41241 -1;41916 -1;41968 -1;36158 -1;42082 -1;42131 -1;42210 -1;42128 -1;42212 -1;42267 -1;42327 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10367 B12288.220;26074 B12288.225;28570 B12288.176;32617 B12288.200;32881 B12288.177;27941 B12288.223;29996 B12288.227;33381 B12288.201;34073 B12288.179;29742 B12288.212;37299 B12288.180;39158 B12288.202;39483 B12288.181;35705 B12288.213;37631 B12288.238;39922 B12288.203;40066 B12288.183;33314 B12288.232;40977 B12288.184;41137 B12288.233;41238 B12288.185;41129 B12288.230;41241 B12288.186;41916 B12288.234;41968 B12288.187;36158 B12288.231;42082 B12288.188;42131 B12288.235;42210 B12288.189;42128 B12288.215;42212 B12288.190;42267 B12288.207;42327 B12288.191"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10373 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2994309) 67108864, degreeTerms% "10373 1;10379 -1;18730 -1;20491 -1;20499 -1;21292 -1;27323 -1;29392 -1;29407 -1;31918 -1;28573 -1;29999 -1;32884 -1;34083 -1;37288 -1;37602 -1;39486 -1;40067 -1;28587 -1;32897 -1;30022 -1;34101 -1;37306 -1;39504 -1;37641 -1;40092 -1;40986 -1;41243 -1;41263 -1;41969 -1;42083 -1;42213 -1;42220 -1;42328 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10379 B12288.220;18730 B12288.160;20491 B12288.161;20499 B12288.162;21292 B12288.163;27323 B12288.164;29392 B12288.165;29407 B12288.166;31918 B12288.167;28573 B12288.168;29999 B12288.226;32884 B12288.170;34083 B12288.171;37288 B12288.172;37602 B12288.228;39486 B12288.174;40067 B12288.175;28587 B12288.176;32897 B12288.177;30022 B12288.178;34101 B12288.179;37306 B12288.180;39504 B12288.181;37641 B12288.238;40092 B12288.183;40986 B12288.184;41243 B12288.185;41263 B12288.186;41969 B12288.187;42083 B12288.188;42213 B12288.189;42220 B12288.190;42328 B12288.191"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10373 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-411691) 33554432, degreeTerms% "10373 1;10378 -1;19107 -1;20491 -1;21106 -1;21292 -1;27813 -1;29392 -1;31753 -1;31918 -1;27934 -1;29999 -1;33395 -1;34083 -1;35684 -1;37602 -1;39925 -1;40067 -1;32639 -1;32897 -1;33437 -1;34101 -1;39179 -1;39504 -1;39937 -1;40092 -1;41135 -1;41243 -1;41919 -1;41969 -1;42089 -1;42213 -1;42268 -1;42328 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10378 B12288.220;19107 B12288.192;20491 B12288.161;21106 B12288.193;21292 B12288.163;27813 B12288.194;29392 B12288.165;31753 B12288.195;31918 B12288.167;27934 B12288.229;29999 B12288.226;33395 B12288.197;34083 B12288.171;35684 B12288.198;37602 B12288.228;39925 B12288.199;40067 B12288.175;32639 B12288.200;32897 B12288.177;33437 B12288.201;34101 B12288.179;39179 B12288.202;39504 B12288.181;39937 B12288.203;40092 B12288.183;41135 B12288.239;41243 B12288.185;41919 B12288.221;41969 B12288.187;42089 B12288.206;42213 B12288.189;42268 B12288.207;42328 B12288.191"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10373 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (249695) 67108864, degreeTerms% "10373 1;10377 -1;19140 -1;20499 -1;21106 -1;21292 -1;27862 -1;29407 -1;31753 -1;31918 -1;32621 -1;32884 -1;33395 -1;34083 -1;39161 -1;39486 -1;39925 -1;40067 -1;27964 -1;30022 -1;33437 -1;34101 -1;35713 -1;37641 -1;39937 -1;40092 -1;41141 -1;41263 -1;41919 -1;41969 -1;42116 -1;42220 -1;42268 -1;42328 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10377 B12288.220;19140 B12288.222;20499 B12288.162;21106 B12288.193;21292 B12288.163;27862 B12288.209;29407 B12288.166;31753 B12288.195;31918 B12288.167;32621 B12288.217;32884 B12288.170;33395 B12288.197;34083 B12288.171;39161 B12288.211;39486 B12288.174;39925 B12288.199;40067 B12288.175;27964 B12288.223;30022 B12288.178;33437 B12288.201;34101 B12288.179;35713 B12288.213;37641 B12288.238;39937 B12288.203;40092 B12288.183;41141 B12288.243;41263 B12288.186;41919 B12288.221;41969 B12288.187;42116 B12288.215;42220 B12288.190;42268 B12288.207;42328 B12288.191"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10373 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-200077) 67108864, degreeTerms% "10373 1;10376 -1;25647 -1;27323 -1;27813 -1;29392 -1;27862 -1;29407 -1;31753 -1;31918 -1;29699 -1;37288 -1;35684 -1;37602 -1;39161 -1;39486 -1;39925 -1;40067 -1;29718 -1;37306 -1;39179 -1;39504 -1;35713 -1;37641 -1;39937 -1;40092 -1;36140 -1;42083 -1;42089 -1;42213 -1;42116 -1;42220 -1;42268 -1;42328 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10376 B12288.220;25647 B12288.208;27323 B12288.164;27813 B12288.194;29392 B12288.165;27862 B12288.209;29407 B12288.166;31753 B12288.195;31918 B12288.167;29699 B12288.210;37288 B12288.172;35684 B12288.198;37602 B12288.228;39161 B12288.211;39486 B12288.174;39925 B12288.199;40067 B12288.175;29718 B12288.212;37306 B12288.180;39179 B12288.202;39504 B12288.181;35713 B12288.213;37641 B12288.238;39937 B12288.203;40092 B12288.183;36140 B12288.214;42083 B12288.188;42089 B12288.206;42213 B12288.189;42116 B12288.215;42220 B12288.190;42268 B12288.207;42328 B12288.191"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10373 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1554781) 67108864, degreeTerms% "10373 1;10375 -1;26085 -1;28573 -1;27934 -1;29999 -1;32621 -1;32884 -1;33395 -1;34083 -1;29699 -1;37288 -1;35684 -1;37602 -1;39161 -1;39486 -1;39925 -1;40067 -1;33329 -1;40986 -1;41135 -1;41243 -1;41141 -1;41263 -1;41919 -1;41969 -1;36140 -1;42083 -1;42089 -1;42213 -1;42116 -1;42220 -1;42268 -1;42328 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10375 B12288.220;26085 B12288.216;28573 B12288.168;27934 B12288.229;29999 B12288.226;32621 B12288.217;32884 B12288.170;33395 B12288.197;34083 B12288.171;29699 B12288.210;37288 B12288.172;35684 B12288.198;37602 B12288.228;39161 B12288.211;39486 B12288.174;39925 B12288.199;40067 B12288.175;33329 B12288.218;40986 B12288.184;41135 B12288.239;41243 B12288.185;41141 B12288.243;41263 B12288.186;41919 B12288.221;41969 B12288.187;36140 B12288.214;42083 B12288.188;42089 B12288.206;42213 B12288.189;42116 B12288.215;42220 B12288.190;42268 B12288.207;42328 B12288.191"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10373 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1886801) 67108864, degreeTerms% "10373 1;10374 -1;26103 -1;28587 -1;32639 -1;32897 -1;27964 -1;30022 -1;33437 -1;34101 -1;29718 -1;37306 -1;39179 -1;39504 -1;35713 -1;37641 -1;39937 -1;40092 -1;33329 -1;40986 -1;41135 -1;41243 -1;41141 -1;41263 -1;41919 -1;41969 -1;36140 -1;42083 -1;42089 -1;42213 -1;42116 -1;42220 -1;42268 -1;42328 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10374 B12288.220;26103 B12288.225;28587 B12288.176;32639 B12288.200;32897 B12288.177;27964 B12288.223;30022 B12288.178;33437 B12288.201;34101 B12288.179;29718 B12288.212;37306 B12288.180;39179 B12288.202;39504 B12288.181;35713 B12288.213;37641 B12288.238;39937 B12288.203;40092 B12288.183;33329 B12288.218;40986 B12288.184;41135 B12288.239;41243 B12288.185;41141 B12288.243;41263 B12288.186;41919 B12288.221;41969 B12288.187;36140 B12288.214;42083 B12288.188;42089 B12288.206;42213 B12288.189;42116 B12288.215;42220 B12288.190;42268 B12288.207;42328 B12288.191"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10380 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (315927) 16777216, degreeTerms% "10380 1;10386 -1;18731 -1;20492 -1;20500 -1;21294 -1;27327 -1;29394 -1;29408 -1;31920 -1;28574 -1;30001 -1;32885 -1;34084 -1;37290 -1;37605 -1;39487 -1;40068 -1;28584 -1;32895 -1;30021 -1;34099 -1;37308 -1;39505 -1;37643 -1;40093 -1;40981 -1;41244 -1;41262 -1;41970 -1;42084 -1;42214 -1;42221 -1;42329 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10386 B12288.220;18731 B12288.160;20492 B12288.161;20500 B12288.162;21294 B12288.163;27327 B12288.164;29394 B12288.165;29408 B12288.166;31920 B12288.167;28574 B12288.168;30001 B12288.226;32885 B12288.170;34084 B12288.171;37290 B12288.172;37605 B12288.228;39487 B12288.174;40068 B12288.175;28584 B12288.176;32895 B12288.177;30021 B12288.178;34099 B12288.179;37308 B12288.180;39505 B12288.181;37643 B12288.238;40093 B12288.183;40981 B12288.184;41244 B12288.185;41262 B12288.186;41970 B12288.187;42084 B12288.188;42214 B12288.189;42221 B12288.190;42329 B12288.191"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10380 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1725473) 67108864, degreeTerms% "10380 1;10385 -1;19108 -1;20492 -1;21107 -1;21294 -1;27816 -1;29394 -1;31755 -1;31920 -1;27936 -1;30001 -1;33396 -1;34084 -1;35685 -1;37605 -1;39926 -1;40068 -1;32634 -1;32895 -1;33432 -1;34099 -1;39180 -1;39505 -1;39938 -1;40093 -1;41136 -1;41244 -1;41920 -1;41970 -1;42096 -1;42214 -1;42269 -1;42329 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10385 B12288.220;19108 B12288.192;20492 B12288.161;21107 B12288.193;21294 B12288.163;27816 B12288.194;29394 B12288.165;31755 B12288.195;31920 B12288.167;27936 B12288.229;30001 B12288.226;33396 B12288.197;34084 B12288.171;35685 B12288.198;37605 B12288.228;39926 B12288.199;40068 B12288.175;32634 B12288.200;32895 B12288.177;33432 B12288.201;34099 B12288.179;39180 B12288.202;39505 B12288.181;39938 B12288.203;40093 B12288.183;41136 B12288.233;41244 B12288.185;41920 B12288.234;41970 B12288.187;42096 B12288.206;42214 B12288.189;42269 B12288.207;42329 B12288.191"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10380 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (2821195) 67108864, degreeTerms% "10380 1;10384 -1;19141 -1;20500 -1;21107 -1;21294 -1;27864 -1;29408 -1;31755 -1;31920 -1;32622 -1;32885 -1;33396 -1;34084 -1;39162 -1;39487 -1;39926 -1;40068 -1;27960 -1;30021 -1;33432 -1;34099 -1;35716 -1;37643 -1;39938 -1;40093 -1;41134 -1;41262 -1;41920 -1;41970 -1;42118 -1;42221 -1;42269 -1;42329 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10384 B12288.220;19141 B12288.222;20500 B12288.162;21107 B12288.193;21294 B12288.163;27864 B12288.209;29408 B12288.166;31755 B12288.195;31920 B12288.167;32622 B12288.217;32885 B12288.170;33396 B12288.197;34084 B12288.171;39162 B12288.211;39487 B12288.174;39926 B12288.199;40068 B12288.175;27960 B12288.240;30021 B12288.178;33432 B12288.201;34099 B12288.179;35716 B12288.213;37643 B12288.238;39938 B12288.203;40093 B12288.183;41134 B12288.230;41262 B12288.186;41920 B12288.234;41970 B12288.187;42118 B12288.215;42221 B12288.190;42269 B12288.207;42329 B12288.191"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12448
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12464

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10380 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2459825) 33554432, degreeTerms% "10380 1;10383 -1;25653 -1;27327 -1;27816 -1;29394 -1;27864 -1;29408 -1;31755 -1;31920 -1;29706 -1;37290 -1;35685 -1;37605 -1;39162 -1;39487 -1;39926 -1;40068 -1;29721 -1;37308 -1;39180 -1;39505 -1;35716 -1;37643 -1;39938 -1;40093 -1;36145 -1;42084 -1;42096 -1;42214 -1;42118 -1;42221 -1;42269 -1;42329 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10383 B12288.220;25653 B12288.208;27327 B12288.164;27816 B12288.194;29394 B12288.165;27864 B12288.209;29408 B12288.166;31755 B12288.195;31920 B12288.167;29706 B12288.210;37290 B12288.172;35685 B12288.198;37605 B12288.228;39162 B12288.211;39487 B12288.174;39926 B12288.199;40068 B12288.175;29721 B12288.212;37308 B12288.180;39180 B12288.202;39505 B12288.181;35716 B12288.213;37643 B12288.238;39938 B12288.203;40093 B12288.183;36145 B12288.214;42084 B12288.188;42096 B12288.206;42214 B12288.189;42118 B12288.215;42221 B12288.190;42269 B12288.207;42329 B12288.191"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10380 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1158677) 67108864, degreeTerms% "10380 1;10382 -1;26086 -1;28574 -1;27936 -1;30001 -1;32622 -1;32885 -1;33396 -1;34084 -1;29706 -1;37290 -1;35685 -1;37605 -1;39162 -1;39487 -1;39926 -1;40068 -1;33312 -1;40981 -1;41136 -1;41244 -1;41134 -1;41262 -1;41920 -1;41970 -1;36145 -1;42084 -1;42096 -1;42214 -1;42118 -1;42221 -1;42269 -1;42329 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10382 B12288.220;26086 B12288.216;28574 B12288.168;27936 B12288.229;30001 B12288.226;32622 B12288.217;32885 B12288.170;33396 B12288.197;34084 B12288.171;29706 B12288.210;37290 B12288.172;35685 B12288.198;37605 B12288.228;39162 B12288.211;39487 B12288.174;39926 B12288.199;40068 B12288.175;33312 B12288.232;40981 B12288.184;41136 B12288.233;41244 B12288.185;41134 B12288.230;41262 B12288.186;41920 B12288.234;41970 B12288.187;36145 B12288.214;42084 B12288.188;42096 B12288.206;42214 B12288.189;42118 B12288.215;42221 B12288.190;42269 B12288.207;42329 B12288.191"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10380 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (572187) 16777216, degreeTerms% "10380 1;10381 -1;26076 -1;28584 -1;32634 -1;32895 -1;27960 -1;30021 -1;33432 -1;34099 -1;29721 -1;37308 -1;39180 -1;39505 -1;35716 -1;37643 -1;39938 -1;40093 -1;33312 -1;40981 -1;41136 -1;41244 -1;41134 -1;41262 -1;41920 -1;41970 -1;36145 -1;42084 -1;42096 -1;42214 -1;42118 -1;42221 -1;42269 -1;42329 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10381 B12288.220;26076 B12288.225;28584 B12288.176;32634 B12288.200;32895 B12288.177;27960 B12288.240;30021 B12288.178;33432 B12288.201;34099 B12288.179;29721 B12288.212;37308 B12288.180;39180 B12288.202;39505 B12288.181;35716 B12288.213;37643 B12288.238;39938 B12288.203;40093 B12288.183;33312 B12288.232;40981 B12288.184;41136 B12288.233;41244 B12288.185;41134 B12288.230;41262 B12288.186;41920 B12288.234;41970 B12288.187;36145 B12288.214;42084 B12288.188;42096 B12288.206;42214 B12288.189;42118 B12288.215;42221 B12288.190;42269 B12288.207;42329 B12288.191"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10387 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (168963) 67108864, degreeTerms% "10387 1;10391 -1;18732 -1;20493 -2;21295 -1;27324 -1;29395 -2;31921 -1;28577 -2;30007 -2;32887 -2;34087 -2;37291 -2;37611 -2;39489 -2;40072 -2;40987 -1;41248 -2;41971 -1;42085 -1;42215 -2;42330 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10391 B12288.159;18732 B12288.160;20493 B12288.161;20493 B12288.162;21295 B12288.163;27324 B12288.164;29395 B12288.165;29395 B12288.166;31921 B12288.167;28577 B12288.168;30007 B12288.226;32887 B12288.170;34087 B12288.171;37291 B12288.172;37611 B12288.228;39489 B12288.174;40072 B12288.175;28577 B12288.176;32887 B12288.177;30007 B12288.227;34087 B12288.179;37291 B12288.180;39489 B12288.181;37611 B12288.238;40072 B12288.183;40987 B12288.184;41248 B12288.185;41248 B12288.186;41971 B12288.187;42085 B12288.188;42215 B12288.189;42215 B12288.190;42330 B12288.191"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10387 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-141449) 33554432, degreeTerms% "10387 1;10390 -1;19113 -1;20493 -1;21109 -1;21295 -1;27820 -1;29395 -1;31756 -1;31921 -1;27943 -1;30007 -1;33402 -2;34087 -2;35688 -1;37611 -1;39928 -2;40072 -2;32625 -1;32887 -1;39164 -1;39489 -1;41139 -1;41248 -1;41923 -1;41971 -1;42092 -1;42215 -1;42270 -1;42330 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10390 B12288.159;19113 B12288.192;20493 B12288.161;21109 B12288.193;21295 B12288.163;27820 B12288.194;29395 B12288.165;31756 B12288.195;31921 B12288.167;27943 B12288.229;30007 B12288.226;33402 B12288.197;34087 B12288.171;35688 B12288.198;37611 B12288.228;39928 B12288.199;40072 B12288.175;32625 B12288.200;32887 B12288.177;33402 B12288.201;34087 B12288.179;39164 B12288.202;39489 B12288.181;39928 B12288.203;40072 B12288.183;41139 B12288.239;41248 B12288.185;41923 B12288.221;41971 B12288.187;42092 B12288.206;42215 B12288.189;42270 B12288.207;42330 B12288.191"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10387 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-141449) 33554432, degreeTerms% "10387 1;10390 -1;19113 -1;20493 -1;21109 -1;21295 -1;27820 -1;29395 -1;31756 -1;31921 -1;32625 -1;32887 -1;33402 -2;34087 -2;39164 -1;39489 -1;39928 -2;40072 -2;27943 -1;30007 -1;35688 -1;37611 -1;41139 -1;41248 -1;41923 -1;41971 -1;42092 -1;42215 -1;42270 -1;42330 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10390 B12288.159;19113 B12288.192;20493 B12288.161;21109 B12288.193;21295 B12288.163;27820 B12288.194;29395 B12288.165;31756 B12288.195;31921 B12288.167;27943 B12288.229;30007 B12288.226;33402 B12288.197;34087 B12288.171;35688 B12288.198;37611 B12288.228;39928 B12288.199;40072 B12288.175;32625 B12288.200;32887 B12288.177;33402 B12288.201;34087 B12288.179;39164 B12288.202;39489 B12288.181;39928 B12288.203;40072 B12288.183;41139 B12288.239;41248 B12288.185;41923 B12288.221;41971 B12288.187;42092 B12288.206;42215 B12288.189;42270 B12288.207;42330 B12288.191"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10387 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-4599819) 67108864, degreeTerms% "10387 1;10389 -1;25648 -1;27324 -1;27820 -2;29395 -2;31756 -1;31921 -1;29701 -2;37291 -2;35688 -2;37611 -2;39164 -2;39489 -2;39928 -2;40072 -2;36141 -1;42085 -1;42092 -2;42215 -2;42270 -1;42330 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10389 B12288.159;25648 B12288.208;27324 B12288.164;27820 B12288.194;29395 B12288.165;27820 B12288.209;29395 B12288.166;31756 B12288.195;31921 B12288.167;29701 B12288.210;37291 B12288.172;35688 B12288.198;37611 B12288.228;39164 B12288.211;39489 B12288.174;39928 B12288.199;40072 B12288.175;29701 B12288.212;37291 B12288.180;39164 B12288.202;39489 B12288.181;35688 B12288.213;37611 B12288.238;39928 B12288.203;40072 B12288.183;36141 B12288.214;42085 B12288.188;42092 B12288.206;42215 B12288.189;42092 B12288.215;42215 B12288.190;42270 B12288.207;42330 B12288.191"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10387 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-4421137) 67108864, degreeTerms% "10387 1;10388 -1;26089 -1;28577 -1;27943 -1;30007 -1;32625 -1;32887 -1;33402 -1;34087 -1;29701 -1;37291 -1;35688 -1;37611 -1;39164 -1;39489 -1;39928 -1;40072 -1;33330 -1;40987 -1;41139 -2;41248 -2;41923 -1;41971 -1;36141 -1;42085 -1;42092 -2;42215 -2;42270 -1;42330 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10388 B12288.159;26089 B12288.216;28577 B12288.168;27943 B12288.229;30007 B12288.226;32625 B12288.217;32887 B12288.170;33402 B12288.197;34087 B12288.171;29701 B12288.210;37291 B12288.172;35688 B12288.198;37611 B12288.228;39164 B12288.211;39489 B12288.174;39928 B12288.199;40072 B12288.175;33330 B12288.218;40987 B12288.184;41139 B12288.239;41248 B12288.185;41139 B12288.243;41248 B12288.186;41923 B12288.221;41971 B12288.187;36141 B12288.214;42085 B12288.188;42092 B12288.206;42215 B12288.189;42092 B12288.215;42215 B12288.190;42270 B12288.207;42330 B12288.191"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10387 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-4421137) 67108864, degreeTerms% "10387 1;10388 -1;26089 -1;28577 -1;32625 -1;32887 -1;27943 -1;30007 -1;33402 -1;34087 -1;29701 -1;37291 -1;39164 -1;39489 -1;35688 -1;37611 -1;39928 -1;40072 -1;33330 -1;40987 -1;41139 -2;41248 -2;41923 -1;41971 -1;36141 -1;42085 -1;42092 -2;42215 -2;42270 -1;42330 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10388 B12288.159;26089 B12288.216;28577 B12288.168;27943 B12288.229;30007 B12288.226;32625 B12288.217;32887 B12288.170;33402 B12288.197;34087 B12288.171;29701 B12288.210;37291 B12288.172;35688 B12288.198;37611 B12288.228;39164 B12288.211;39489 B12288.174;39928 B12288.199;40072 B12288.175;33330 B12288.218;40987 B12288.184;41139 B12288.239;41248 B12288.185;41139 B12288.243;41248 B12288.186;41923 B12288.221;41971 B12288.187;36141 B12288.214;42085 B12288.188;42092 B12288.206;42215 B12288.189;42092 B12288.215;42215 B12288.190;42270 B12288.207;42330 B12288.191"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10392 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (429119) 8388608, degreeTerms% "10392 1;10398 -1;18733 -1;20494 -1;20497 -1;21297 -1;27328 -1;29396 -1;29404 -1;31923 -1;28575 -1;30005 -1;32886 -1;34086 -1;37293 -1;37613 -1;39490 -1;40073 -1;28581 -1;32891 -1;30019 -1;34092 -1;37302 -1;39495 -1;37635 -1;40078 -1;40983 -1;41247 -1;41253 -1;41972 -1;42086 -1;42216 -1;42218 -1;42331 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10398 B12288.220;18733 B12288.160;20494 B12288.161;20497 B12288.162;21297 B12288.163;27328 B12288.164;29396 B12288.165;29404 B12288.166;31923 B12288.167;28575 B12288.168;30005 B12288.226;32886 B12288.170;34086 B12288.171;37293 B12288.172;37613 B12288.228;39490 B12288.174;40073 B12288.175;28581 B12288.176;32891 B12288.177;30019 B12288.227;34092 B12288.179;37302 B12288.180;39495 B12288.181;37635 B12288.238;40078 B12288.183;40983 B12288.244;41247 B12288.185;41253 B12288.186;41972 B12288.187;42086 B12288.188;42216 B12288.189;42218 B12288.190;42331 B12288.191"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10392 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-104041) 8388608, degreeTerms% "10392 1;10397 -1;19114 -1;20494 -1;21110 -1;21297 -1;27822 -1;29396 -1;31758 -1;31923 -1;27939 -1;30005 -1;33400 -1;34086 -1;35690 -1;37613 -1;39929 -1;40073 -1;32630 -1;32891 -1;33410 -1;34092 -1;39170 -1;39495 -1;39932 -1;40078 -1;41128 -1;41247 -1;41922 -1;41972 -1;42095 -1;42216 -1;42271 -1;42331 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10397 B12288.220;19114 B12288.192;20494 B12288.161;21110 B12288.193;21297 B12288.163;27822 B12288.194;29396 B12288.165;31758 B12288.195;31923 B12288.167;27939 B12288.229;30005 B12288.226;33400 B12288.197;34086 B12288.171;35690 B12288.198;37613 B12288.228;39929 B12288.199;40073 B12288.175;32630 B12288.200;32891 B12288.177;33410 B12288.201;34092 B12288.179;39170 B12288.202;39495 B12288.181;39932 B12288.203;40078 B12288.183;41128 B12288.233;41247 B12288.185;41922 B12288.245;41972 B12288.187;42095 B12288.206;42216 B12288.189;42271 B12288.207;42331 B12288.191"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10392 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-11287451) 67108864, degreeTerms% "10392 1;10396 -1;19120 -1;20497 -1;21110 -1;21297 -1;27844 -1;29404 -1;31758 -1;31923 -1;32623 -1;32886 -1;33400 -1;34086 -1;39165 -1;39490 -1;39929 -1;40073 -1;27951 -1;30019 -1;33410 -1;34092 -1;35695 -1;37635 -1;39932 -1;40078 -1;41140 -1;41253 -1;41922 -1;41972 -1;42119 -1;42218 -1;42271 -1;42331 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10396 B12288.220;19120 B12288.222;20497 B12288.162;21110 B12288.193;21297 B12288.163;27844 B12288.209;29404 B12288.166;31758 B12288.195;31923 B12288.167;32623 B12288.217;32886 B12288.170;33400 B12288.197;34086 B12288.171;39165 B12288.211;39490 B12288.174;39929 B12288.199;40073 B12288.175;27951 B12288.240;30019 B12288.227;33410 B12288.201;34092 B12288.179;35695 B12288.213;37635 B12288.238;39932 B12288.203;40078 B12288.183;41140 B12288.230;41253 B12288.186;41922 B12288.245;41972 B12288.187;42119 B12288.215;42218 B12288.190;42271 B12288.207;42331 B12288.191"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10392 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-9740843) 67108864, degreeTerms% "10392 1;10395 -1;25654 -1;27328 -1;27822 -1;29396 -1;27844 -1;29404 -1;31758 -1;31923 -1;29704 -1;37293 -1;35690 -1;37613 -1;39165 -1;39490 -1;39929 -1;40073 -1;29723 -1;37302 -1;39170 -1;39495 -1;35695 -1;37635 -1;39932 -1;40078 -1;36143 -1;42086 -1;42095 -1;42216 -1;42119 -1;42218 -1;42271 -1;42331 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10395 B12288.220;25654 B12288.208;27328 B12288.164;27822 B12288.194;29396 B12288.165;27844 B12288.209;29404 B12288.166;31758 B12288.195;31923 B12288.167;29704 B12288.210;37293 B12288.172;35690 B12288.198;37613 B12288.228;39165 B12288.211;39490 B12288.174;39929 B12288.199;40073 B12288.175;29723 B12288.212;37302 B12288.180;39170 B12288.202;39495 B12288.181;35695 B12288.213;37635 B12288.238;39932 B12288.203;40078 B12288.183;36143 B12288.214;42086 B12288.188;42095 B12288.206;42216 B12288.189;42119 B12288.215;42218 B12288.190;42271 B12288.207;42331 B12288.191"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10392 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-5040137) 67108864, degreeTerms% "10392 1;10394 -1;26072 -1;28575 -1;27939 -1;30005 -1;32623 -1;32886 -1;33400 -1;34086 -1;29704 -1;37293 -1;35690 -1;37613 -1;39165 -1;39490 -1;39929 -1;40073 -1;33311 -1;40983 -1;41128 -1;41247 -1;41140 -1;41253 -1;41922 -1;41972 -1;36143 -1;42086 -1;42095 -1;42216 -1;42119 -1;42218 -1;42271 -1;42331 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10394 B12288.220;26072 B12288.216;28575 B12288.168;27939 B12288.229;30005 B12288.226;32623 B12288.217;32886 B12288.170;33400 B12288.197;34086 B12288.171;29704 B12288.210;37293 B12288.172;35690 B12288.198;37613 B12288.228;39165 B12288.211;39490 B12288.174;39929 B12288.199;40073 B12288.175;33311 B12288.218;40983 B12288.244;41128 B12288.233;41247 B12288.185;41140 B12288.230;41253 B12288.186;41922 B12288.245;41972 B12288.187;36143 B12288.214;42086 B12288.188;42095 B12288.206;42216 B12288.189;42119 B12288.215;42218 B12288.190;42271 B12288.207;42331 B12288.191"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10392 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1576321) 33554432, degreeTerms% "10392 1;10393 -1;26094 -1;28581 -1;32630 -1;32891 -1;27951 -1;30019 -1;33410 -1;34092 -1;29723 -1;37302 -1;39170 -1;39495 -1;35695 -1;37635 -1;39932 -1;40078 -1;33311 -1;40983 -1;41128 -1;41247 -1;41140 -1;41253 -1;41922 -1;41972 -1;36143 -1;42086 -1;42095 -1;42216 -1;42119 -1;42218 -1;42271 -1;42331 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10393 B12288.220;26094 B12288.225;28581 B12288.176;32630 B12288.200;32891 B12288.177;27951 B12288.240;30019 B12288.227;33410 B12288.201;34092 B12288.179;29723 B12288.212;37302 B12288.180;39170 B12288.202;39495 B12288.181;35695 B12288.213;37635 B12288.238;39932 B12288.203;40078 B12288.183;33311 B12288.218;40983 B12288.244;41128 B12288.233;41247 B12288.185;41140 B12288.230;41253 B12288.186;41922 B12288.245;41972 B12288.187;36143 B12288.214;42086 B12288.188;42095 B12288.206;42216 B12288.189;42119 B12288.215;42218 B12288.190;42271 B12288.207;42331 B12288.191"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10399 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-104833) 4194304, degreeTerms% "10399 1;10405 -1;18734 -1;20495 -1;20501 -1;21298 -1;27334 -1;29403 -1;29410 -1;31925 -1;28578 -1;30015 -1;32889 -1;34089 -1;37301 -1;37632 -1;39493 -1;40074 -1;28582 -1;32893 -1;30020 -1;34098 -1;37313 -1;39508 -1;37644 -1;40094 -1;40980 -1;41249 -1;41261 -1;41973 -1;42087 -1;42217 -1;42222 -1;42332 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10405 B12288.220;18734 B12288.160;20495 B12288.161;20501 B12288.162;21298 B12288.163;27334 B12288.164;29403 B12288.165;29410 B12288.166;31925 B12288.167;28578 B12288.168;30015 B12288.226;32889 B12288.170;34089 B12288.171;37301 B12288.172;37632 B12288.228;39493 B12288.174;40074 B12288.175;28582 B12288.176;32893 B12288.177;30020 B12288.178;34098 B12288.179;37313 B12288.180;39508 B12288.181;37644 B12288.182;40094 B12288.183;40980 B12288.184;41249 B12288.185;41261 B12288.186;41973 B12288.187;42087 B12288.188;42217 B12288.189;42222 B12288.190;42332 B12288.191"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12464
end
end

/- ENReplay.Batches.Degree.B0195 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows12480

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10399 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2110615) 33554432, degreeTerms% "10399 1;10404 -1;19115 -1;20495 -1;21115 -1;21298 -1;27840 -1;29403 -1;31765 -1;31925 -1;27944 -1;30015 -1;33404 -1;34089 -1;35692 -1;37632 -1;39930 -1;40074 -1;32632 -1;32893 -1;33430 -1;34098 -1;39183 -1;39508 -1;39941 -1;40094 -1;41135 -1;41249 -1;41919 -1;41973 -1;42130 -1;42217 -1;42272 -1;42332 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10404 B12480.0;19115 B12480.1;20495 B12480.2;21115 B12480.3;21298 B12480.4;27840 B12480.5;29403 B12480.6;31765 B12480.7;31925 B12480.8;27944 B12480.9;30015 B12480.10;33404 B12480.11;34089 B12480.12;35692 B12480.13;37632 B12480.14;39930 B12480.15;40074 B12480.16;32632 B12480.17;32893 B12480.18;33430 B12480.19;34098 B12480.20;39183 B12480.21;39508 B12480.22;39941 B12480.23;40094 B12480.24;41135 B12480.25;41249 B12480.26;41919 B12480.27;41973 B12480.28;42130 B12480.29;42217 B12480.30;42272 B12480.31;42332 B12480.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10399 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-985507) 33554432, degreeTerms% "10399 1;10403 -1;19142 -1;20501 -1;21115 -1;21298 -1;27867 -1;29410 -1;31765 -1;31925 -1;32627 -1;32889 -1;33404 -1;34089 -1;39168 -1;39493 -1;39930 -1;40074 -1;27956 -1;30020 -1;33430 -1;34098 -1;35722 -1;37644 -1;39941 -1;40094 -1;41125 -1;41261 -1;41919 -1;41973 -1;42126 -1;42222 -1;42272 -1;42332 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10403 B12480.0;19142 B12480.33;20501 B12480.34;21115 B12480.3;21298 B12480.4;27867 B12480.35;29410 B12480.36;31765 B12480.7;31925 B12480.8;32627 B12480.37;32889 B12480.38;33404 B12480.11;34089 B12480.12;39168 B12480.39;39493 B12480.40;39930 B12480.15;40074 B12480.16;27956 B12480.41;30020 B12480.42;33430 B12480.19;34098 B12480.20;35722 B12480.43;37644 B12480.44;39941 B12480.23;40094 B12480.24;41125 B12480.45;41261 B12480.46;41919 B12480.27;41973 B12480.28;42126 B12480.47;42222 B12480.48;42272 B12480.31;42332 B12480.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10399 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (970785) 16777216, degreeTerms% "10399 1;10402 -1;25666 -1;27334 -1;27840 -1;29403 -1;27867 -1;29410 -1;31765 -1;31925 -1;29748 -1;37301 -1;35692 -1;37632 -1;39168 -1;39493 -1;39930 -1;40074 -1;29739 -1;37313 -1;39183 -1;39508 -1;35722 -1;37644 -1;39941 -1;40094 -1;36154 -1;42087 -1;42130 -1;42217 -1;42126 -1;42222 -1;42272 -1;42332 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10402 B12480.0;25666 B12480.49;27334 B12480.50;27840 B12480.5;29403 B12480.6;27867 B12480.35;29410 B12480.36;31765 B12480.7;31925 B12480.8;29748 B12480.51;37301 B12480.52;35692 B12480.13;37632 B12480.14;39168 B12480.39;39493 B12480.40;39930 B12480.15;40074 B12480.16;29739 B12480.53;37313 B12480.54;39183 B12480.21;39508 B12480.22;35722 B12480.43;37644 B12480.44;39941 B12480.23;40094 B12480.24;36154 B12480.55;42087 B12480.56;42130 B12480.29;42217 B12480.30;42126 B12480.47;42222 B12480.48;42272 B12480.31;42332 B12480.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10399 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3590351) 67108864, degreeTerms% "10399 1;10401 -1;26091 -1;28578 -1;27944 -1;30015 -1;32627 -1;32889 -1;33404 -1;34089 -1;29748 -1;37301 -1;35692 -1;37632 -1;39168 -1;39493 -1;39930 -1;40074 -1;33305 -1;40980 -1;41135 -1;41249 -1;41125 -1;41261 -1;41919 -1;41973 -1;36154 -1;42087 -1;42130 -1;42217 -1;42126 -1;42222 -1;42272 -1;42332 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10401 B12480.0;26091 B12480.57;28578 B12480.58;27944 B12480.9;30015 B12480.10;32627 B12480.37;32889 B12480.38;33404 B12480.11;34089 B12480.12;29748 B12480.51;37301 B12480.52;35692 B12480.13;37632 B12480.14;39168 B12480.39;39493 B12480.40;39930 B12480.15;40074 B12480.16;33305 B12480.59;40980 B12480.60;41135 B12480.25;41249 B12480.26;41125 B12480.45;41261 B12480.46;41919 B12480.27;41973 B12480.28;36154 B12480.55;42087 B12480.56;42130 B12480.29;42217 B12480.30;42126 B12480.47;42222 B12480.48;42272 B12480.31;42332 B12480.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10399 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (327151) 16777216, degreeTerms% "10399 1;10400 -1;26070 -1;28582 -1;32632 -1;32893 -1;27956 -1;30020 -1;33430 -1;34098 -1;29739 -1;37313 -1;39183 -1;39508 -1;35722 -1;37644 -1;39941 -1;40094 -1;33305 -1;40980 -1;41135 -1;41249 -1;41125 -1;41261 -1;41919 -1;41973 -1;36154 -1;42087 -1;42130 -1;42217 -1;42126 -1;42222 -1;42272 -1;42332 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10400 B12480.0;26070 B12480.61;28582 B12480.62;32632 B12480.17;32893 B12480.18;27956 B12480.41;30020 B12480.42;33430 B12480.19;34098 B12480.20;29739 B12480.53;37313 B12480.54;39183 B12480.21;39508 B12480.22;35722 B12480.43;37644 B12480.44;39941 B12480.23;40094 B12480.24;33305 B12480.59;40980 B12480.60;41135 B12480.25;41249 B12480.26;41125 B12480.45;41261 B12480.46;41919 B12480.27;41973 B12480.28;36154 B12480.55;42087 B12480.56;42130 B12480.29;42217 B12480.30;42126 B12480.47;42222 B12480.48;42272 B12480.31;42332 B12480.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10406 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-7729403) 67108864, degreeTerms% "10406 1;10410 -1;18735 -1;20498 -2;21299 -1;27335 -1;29405 -2;31926 -1;28579 -2;30017 -2;32890 -2;34091 -2;37304 -2;37637 -2;39496 -2;40079 -2;40982 -1;41252 -2;41974 -1;42088 -1;42219 -2;42333 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10410 B12480.63;18735 B12480.64;20498 B12480.2;20498 B12480.34;21299 B12480.4;27335 B12480.50;29405 B12480.6;29405 B12480.36;31926 B12480.8;28579 B12480.58;30017 B12480.10;32890 B12480.38;34091 B12480.12;37304 B12480.52;37637 B12480.14;39496 B12480.40;40079 B12480.16;28579 B12480.62;32890 B12480.18;30017 B12480.65;34091 B12480.20;37304 B12480.54;39496 B12480.22;37637 B12480.66;40079 B12480.24;40982 B12480.60;41252 B12480.26;41252 B12480.46;41974 B12480.28;42088 B12480.56;42219 B12480.30;42219 B12480.48;42333 B12480.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10406 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (824327) 67108864, degreeTerms% "10406 1;10409 -1;19121 -1;20498 -1;21117 -1;21299 -1;27846 -1;29405 -1;31766 -1;31926 -1;27947 -1;30017 -1;33408 -2;34091 -2;35697 -1;37637 -1;39933 -2;40079 -2;32628 -1;32890 -1;39171 -1;39496 -1;41127 -1;41252 -1;41921 -1;41974 -1;42127 -1;42219 -1;42273 -1;42333 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10409 B12480.63;19121 B12480.1;20498 B12480.2;21117 B12480.3;21299 B12480.4;27846 B12480.5;29405 B12480.6;31766 B12480.7;31926 B12480.8;27947 B12480.9;30017 B12480.10;33408 B12480.11;34091 B12480.12;35697 B12480.13;37637 B12480.14;39933 B12480.15;40079 B12480.16;32628 B12480.17;32890 B12480.18;33408 B12480.19;34091 B12480.20;39171 B12480.21;39496 B12480.22;39933 B12480.23;40079 B12480.24;41127 B12480.25;41252 B12480.26;41921 B12480.27;41974 B12480.28;42127 B12480.29;42219 B12480.30;42273 B12480.31;42333 B12480.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10406 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (824327) 67108864, degreeTerms% "10406 1;10409 -1;19121 -1;20498 -1;21117 -1;21299 -1;27846 -1;29405 -1;31766 -1;31926 -1;32628 -1;32890 -1;33408 -2;34091 -2;39171 -1;39496 -1;39933 -2;40079 -2;27947 -1;30017 -1;35697 -1;37637 -1;41127 -1;41252 -1;41921 -1;41974 -1;42127 -1;42219 -1;42273 -1;42333 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10409 B12480.63;19121 B12480.1;20498 B12480.2;21117 B12480.3;21299 B12480.4;27846 B12480.5;29405 B12480.6;31766 B12480.7;31926 B12480.8;27947 B12480.9;30017 B12480.10;33408 B12480.11;34091 B12480.12;35697 B12480.13;37637 B12480.14;39933 B12480.15;40079 B12480.16;32628 B12480.17;32890 B12480.18;33408 B12480.19;34091 B12480.20;39171 B12480.21;39496 B12480.22;39933 B12480.23;40079 B12480.24;41127 B12480.25;41252 B12480.26;41921 B12480.27;41974 B12480.28;42127 B12480.29;42219 B12480.30;42273 B12480.31;42333 B12480.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10406 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-13873325) 67108864, degreeTerms% "10406 1;10408 -1;25667 -1;27335 -1;27846 -2;29405 -2;31766 -1;31926 -1;29741 -2;37304 -2;35697 -2;37637 -2;39171 -2;39496 -2;39933 -2;40079 -2;36156 -1;42088 -1;42127 -2;42219 -2;42273 -1;42333 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10408 B12480.63;25667 B12480.49;27335 B12480.50;27846 B12480.5;29405 B12480.6;27846 B12480.35;29405 B12480.36;31766 B12480.7;31926 B12480.8;29741 B12480.51;37304 B12480.52;35697 B12480.13;37637 B12480.14;39171 B12480.39;39496 B12480.40;39933 B12480.15;40079 B12480.16;29741 B12480.53;37304 B12480.54;39171 B12480.21;39496 B12480.22;35697 B12480.43;37637 B12480.66;39933 B12480.23;40079 B12480.24;36156 B12480.67;42088 B12480.56;42127 B12480.29;42219 B12480.30;42127 B12480.47;42219 B12480.48;42273 B12480.31;42333 B12480.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10406 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (248865) 4194304, degreeTerms% "10406 1;10407 -1;26073 -1;28579 -1;27947 -1;30017 -1;32628 -1;32890 -1;33408 -1;34091 -1;29741 -1;37304 -1;35697 -1;37637 -1;39171 -1;39496 -1;39933 -1;40079 -1;33308 -1;40982 -1;41127 -2;41252 -2;41921 -1;41974 -1;36156 -1;42088 -1;42127 -2;42219 -2;42273 -1;42333 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10407 B12480.63;26073 B12480.57;28579 B12480.58;27947 B12480.9;30017 B12480.10;32628 B12480.37;32890 B12480.38;33408 B12480.11;34091 B12480.12;29741 B12480.51;37304 B12480.52;35697 B12480.13;37637 B12480.14;39171 B12480.39;39496 B12480.40;39933 B12480.15;40079 B12480.16;33308 B12480.68;40982 B12480.60;41127 B12480.25;41252 B12480.26;41127 B12480.45;41252 B12480.46;41921 B12480.27;41974 B12480.28;36156 B12480.67;42088 B12480.56;42127 B12480.29;42219 B12480.30;42127 B12480.47;42219 B12480.48;42273 B12480.31;42333 B12480.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10406 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (248865) 4194304, degreeTerms% "10406 1;10407 -1;26073 -1;28579 -1;32628 -1;32890 -1;27947 -1;30017 -1;33408 -1;34091 -1;29741 -1;37304 -1;39171 -1;39496 -1;35697 -1;37637 -1;39933 -1;40079 -1;33308 -1;40982 -1;41127 -2;41252 -2;41921 -1;41974 -1;36156 -1;42088 -1;42127 -2;42219 -2;42273 -1;42333 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10407 B12480.63;26073 B12480.57;28579 B12480.58;27947 B12480.9;30017 B12480.10;32628 B12480.37;32890 B12480.38;33408 B12480.11;34091 B12480.12;29741 B12480.51;37304 B12480.52;35697 B12480.13;37637 B12480.14;39171 B12480.39;39496 B12480.40;39933 B12480.15;40079 B12480.16;33308 B12480.68;40982 B12480.60;41127 B12480.25;41252 B12480.26;41127 B12480.45;41252 B12480.46;41921 B12480.27;41974 B12480.28;36156 B12480.67;42088 B12480.56;42127 B12480.29;42219 B12480.30;42127 B12480.47;42219 B12480.48;42273 B12480.31;42333 B12480.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10411 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-289551) 16777216, degreeTerms% "10411 1;10417 -1;18736 -1;20502 -1;20550 -1;21300 -1;27336 -1;29413 -1;29491 -1;31929 -1;28588 -1;30024 -1;32900 -1;34104 -1;37316 -1;37645 -1;39514 -1;40095 -1;28786 -1;32958 -1;30067 -1;34195 -1;37394 -1;39605 -1;37696 -1;40200 -1;40992 -1;41264 -1;41355 -1;41975 -1;42145 -1;42399 -1;42511 -1;42740 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10417 B12480.69;18736 B12480.70;20502 B12480.71;20550 B12480.72;21300 B12480.73;27336 B12480.74;29413 B12480.75;29491 B12480.76;31929 B12480.77;28588 B12480.78;30024 B12480.79;32900 B12480.80;34104 B12480.81;37316 B12480.82;37645 B12480.83;39514 B12480.84;40095 B12480.85;28786 B12480.86;32958 B12480.87;30067 B12480.88;34195 B12480.89;37394 B12480.90;39605 B12480.91;37696 B12480.92;40200 B12480.93;40992 B12480.94;41264 B12480.95;41355 B12480.96;41975 B12480.97;42145 B12480.98;42399 B12480.99;42511 B12480.100;42740 B12480.101"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10411 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1830061) 67108864, degreeTerms% "10411 1;10416 -1;19143 -1;20502 -1;21131 -1;21300 -1;27868 -1;29413 -1;31769 -1;31929 -1;27965 -1;30024 -1;33440 -1;34104 -1;35783 -1;37645 -1;39943 -1;40095 -1;32708 -1;32958 -1;33932 -1;34195 -1;39267 -1;39605 -1;40004 -1;40200 -1;41143 -1;41264 -1;41924 -1;41975 -1;42334 -1;42399 -1;42620 -1;42740 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10416 B12480.69;19143 B12480.102;20502 B12480.71;21131 B12480.103;21300 B12480.73;27868 B12480.104;29413 B12480.75;31769 B12480.105;31929 B12480.77;27965 B12480.106;30024 B12480.79;33440 B12480.107;34104 B12480.81;35783 B12480.108;37645 B12480.83;39943 B12480.109;40095 B12480.85;32708 B12480.110;32958 B12480.87;33932 B12480.111;34195 B12480.89;39267 B12480.112;39605 B12480.91;40004 B12480.113;40200 B12480.93;41143 B12480.114;41264 B12480.95;41924 B12480.115;41975 B12480.97;42334 B12480.116;42399 B12480.99;42620 B12480.117;42740 B12480.101"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10411 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-879979) 67108864, degreeTerms% "10411 1;10415 -1;19639 -1;20550 -1;21131 -1;21300 -1;29003 -1;29491 -1;31769 -1;31929 -1;32642 -1;32900 -1;33440 -1;34104 -1;39189 -1;39514 -1;39943 -1;40095 -1;29392 -1;30067 -1;33932 -1;34195 -1;37602 -1;37696 -1;40004 -1;40200 -1;41186 -1;41355 -1;41924 -1;41975 -1;42454 -1;42511 -1;42620 -1;42740 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10415 B12480.69;19639 B12480.118;20550 B12480.72;21131 B12480.103;21300 B12480.73;29003 B12480.119;29491 B12480.76;31769 B12480.105;31929 B12480.77;32642 B12480.120;32900 B12480.80;33440 B12480.107;34104 B12480.81;39189 B12480.121;39514 B12480.84;39943 B12480.109;40095 B12480.85;29392 B12480.122;30067 B12480.88;33932 B12480.111;34195 B12480.89;37602 B12480.123;37696 B12480.92;40004 B12480.113;40200 B12480.93;41186 B12480.124;41355 B12480.96;41924 B12480.115;41975 B12480.97;42454 B12480.125;42511 B12480.100;42620 B12480.117;42740 B12480.101"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10411 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-762783) 67108864, degreeTerms% "10411 1;10414 -1;25817 -1;27336 -1;27868 -1;29413 -1;29003 -1;29491 -1;31769 -1;31929 -1;33217 -1;37316 -1;35783 -1;37645 -1;39189 -1;39514 -1;39943 -1;40095 -1;37107 -1;37394 -1;39267 -1;39605 -1;37602 -1;37696 -1;40004 -1;40200 -1;42089 -1;42145 -1;42334 -1;42399 -1;42454 -1;42511 -1;42620 -1;42740 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10414 B12480.69;25817 B12480.126;27336 B12480.74;27868 B12480.104;29413 B12480.75;29003 B12480.119;29491 B12480.76;31769 B12480.105;31929 B12480.77;33217 B12480.127;37316 B12480.82;35783 B12480.108;37645 B12480.83;39189 B12480.121;39514 B12480.84;39943 B12480.109;40095 B12480.85;37107 B12480.128;37394 B12480.90;39267 B12480.112;39605 B12480.91;37602 B12480.123;37696 B12480.92;40004 B12480.113;40200 B12480.93;42089 B12480.129;42145 B12480.98;42334 B12480.116;42399 B12480.99;42454 B12480.125;42511 B12480.100;42620 B12480.117;42740 B12480.101"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10411 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1772957) 67108864, degreeTerms% "10411 1;10413 -1;26624 -1;28588 -1;27965 -1;30024 -1;32642 -1;32900 -1;33440 -1;34104 -1;33217 -1;37316 -1;35783 -1;37645 -1;39189 -1;39514 -1;39943 -1;40095 -1;39179 -1;40992 -1;41143 -1;41264 -1;41186 -1;41355 -1;41924 -1;41975 -1;42089 -1;42145 -1;42334 -1;42399 -1;42454 -1;42511 -1;42620 -1;42740 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10413 B12480.69;26624 B12480.130;28588 B12480.78;27965 B12480.106;30024 B12480.79;32642 B12480.120;32900 B12480.80;33440 B12480.107;34104 B12480.81;33217 B12480.127;37316 B12480.82;35783 B12480.108;37645 B12480.83;39189 B12480.121;39514 B12480.84;39943 B12480.109;40095 B12480.85;39179 B12480.131;40992 B12480.94;41143 B12480.114;41264 B12480.95;41186 B12480.124;41355 B12480.96;41924 B12480.115;41975 B12480.97;42089 B12480.129;42145 B12480.98;42334 B12480.116;42399 B12480.99;42454 B12480.125;42511 B12480.100;42620 B12480.117;42740 B12480.101"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12480
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12496

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10411 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-357655) 33554432, degreeTerms% "10411 1;10412 -1;28145 -1;28786 -1;32708 -1;32958 -1;29392 -1;30067 -1;33932 -1;34195 -1;37107 -1;37394 -1;39267 -1;39605 -1;37602 -1;37696 -1;40004 -1;40200 -1;39179 -1;40992 -1;41143 -1;41264 -1;41186 -1;41355 -1;41924 -1;41975 -1;42089 -1;42145 -1;42334 -1;42399 -1;42454 -1;42511 -1;42620 -1;42740 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10412 B12480.69;28145 B12480.132;28786 B12480.86;32708 B12480.110;32958 B12480.87;29392 B12480.122;30067 B12480.88;33932 B12480.111;34195 B12480.89;37107 B12480.128;37394 B12480.90;39267 B12480.112;39605 B12480.91;37602 B12480.123;37696 B12480.92;40004 B12480.113;40200 B12480.93;39179 B12480.131;40992 B12480.94;41143 B12480.114;41264 B12480.95;41186 B12480.124;41355 B12480.96;41924 B12480.115;41975 B12480.97;42089 B12480.129;42145 B12480.98;42334 B12480.116;42399 B12480.99;42454 B12480.125;42511 B12480.100;42620 B12480.117;42740 B12480.101"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10418 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2484153) 67108864, degreeTerms% "10418 1;10424 -1;18737 -1;20503 -1;20551 -1;21301 -1;27337 -1;29414 -1;29492 -1;31930 -1;28590 -1;30027 -1;32902 -1;34107 -1;37317 -1;37647 -1;39516 -1;40097 -1;28787 -1;32960 -1;30070 -1;34198 -1;37396 -1;39607 -1;37698 -1;40202 -1;40996 -1;41267 -1;41359 -1;41978 -1;42146 -1;42400 -1;42512 -1;42741 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10424 B12480.69;18737 B12480.70;20503 B12480.71;20551 B12480.72;21301 B12480.73;27337 B12480.74;29414 B12480.75;29492 B12480.76;31930 B12480.77;28590 B12480.78;30027 B12480.79;32902 B12480.80;34107 B12480.81;37317 B12480.82;37647 B12480.83;39516 B12480.84;40097 B12480.85;28787 B12480.86;32960 B12480.87;30070 B12480.88;34198 B12480.89;37396 B12480.90;39607 B12480.91;37698 B12480.92;40202 B12480.93;40996 B12480.94;41267 B12480.95;41359 B12480.96;41978 B12480.97;42146 B12480.98;42400 B12480.99;42512 B12480.100;42741 B12480.101"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10418 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2869657) 67108864, degreeTerms% "10418 1;10423 -1;19148 -1;20503 -1;21136 -1;21301 -1;27873 -1;29414 -1;31770 -1;31930 -1;27971 -1;30027 -1;33446 -1;34107 -1;35786 -1;37647 -1;39944 -1;40097 -1;32710 -1;32960 -1;33934 -1;34198 -1;39268 -1;39607 -1;40005 -1;40202 -1;41145 -1;41267 -1;41926 -1;41978 -1;42335 -1;42400 -1;42621 -1;42741 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10423 B12480.69;19148 B12480.102;20503 B12480.71;21136 B12480.103;21301 B12480.73;27873 B12480.104;29414 B12480.75;31770 B12480.105;31930 B12480.77;27971 B12480.106;30027 B12480.79;33446 B12480.107;34107 B12480.81;35786 B12480.108;37647 B12480.83;39944 B12480.109;40097 B12480.85;32710 B12480.110;32960 B12480.87;33934 B12480.111;34198 B12480.89;39268 B12480.112;39607 B12480.91;40005 B12480.113;40202 B12480.93;41145 B12480.133;41267 B12480.95;41926 B12480.134;41978 B12480.97;42335 B12480.116;42400 B12480.99;42621 B12480.117;42741 B12480.101"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10418 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1000593) 33554432, degreeTerms% "10418 1;10422 -1;19640 -1;20551 -1;21136 -1;21301 -1;29004 -1;29492 -1;31770 -1;31930 -1;32644 -1;32902 -1;33446 -1;34107 -1;39190 -1;39516 -1;39944 -1;40097 -1;29393 -1;30070 -1;33934 -1;34198 -1;37603 -1;37698 -1;40005 -1;40202 -1;41189 -1;41359 -1;41926 -1;41978 -1;42455 -1;42512 -1;42621 -1;42741 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10422 B12480.69;19640 B12480.118;20551 B12480.72;21136 B12480.103;21301 B12480.73;29004 B12480.119;29492 B12480.76;31770 B12480.105;31930 B12480.77;32644 B12480.120;32902 B12480.80;33446 B12480.107;34107 B12480.81;39190 B12480.121;39516 B12480.84;39944 B12480.109;40097 B12480.85;29393 B12480.122;30070 B12480.88;33934 B12480.111;34198 B12480.89;37603 B12480.123;37698 B12480.92;40005 B12480.113;40202 B12480.93;41189 B12480.124;41359 B12480.96;41926 B12480.134;41978 B12480.97;42455 B12480.125;42512 B12480.100;42621 B12480.117;42741 B12480.101"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10418 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-198671) 8388608, degreeTerms% "10418 1;10421 -1;25787 -1;27337 -1;27873 -1;29414 -1;29004 -1;29492 -1;31770 -1;31930 -1;33178 -1;37317 -1;35786 -1;37647 -1;39190 -1;39516 -1;39944 -1;40097 -1;37093 -1;37396 -1;39268 -1;39607 -1;37603 -1;37698 -1;40005 -1;40202 -1;42090 -1;42146 -1;42335 -1;42400 -1;42455 -1;42512 -1;42621 -1;42741 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10421 B12480.69;25787 B12480.126;27337 B12480.74;27873 B12480.104;29414 B12480.75;29004 B12480.119;29492 B12480.76;31770 B12480.105;31930 B12480.77;33178 B12480.127;37317 B12480.82;35786 B12480.108;37647 B12480.83;39190 B12480.121;39516 B12480.84;39944 B12480.109;40097 B12480.85;37093 B12480.128;37396 B12480.90;39268 B12480.112;39607 B12480.91;37603 B12480.123;37698 B12480.92;40005 B12480.113;40202 B12480.93;42090 B12480.129;42146 B12480.98;42335 B12480.116;42400 B12480.99;42455 B12480.125;42512 B12480.100;42621 B12480.117;42741 B12480.101"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10418 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1231691) 33554432, degreeTerms% "10418 1;10420 -1;26628 -1;28590 -1;27971 -1;30027 -1;32644 -1;32902 -1;33446 -1;34107 -1;33178 -1;37317 -1;35786 -1;37647 -1;39190 -1;39516 -1;39944 -1;40097 -1;39181 -1;40996 -1;41145 -1;41267 -1;41189 -1;41359 -1;41926 -1;41978 -1;42090 -1;42146 -1;42335 -1;42400 -1;42455 -1;42512 -1;42621 -1;42741 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10420 B12480.69;26628 B12480.130;28590 B12480.78;27971 B12480.106;30027 B12480.79;32644 B12480.120;32902 B12480.80;33446 B12480.107;34107 B12480.81;33178 B12480.127;37317 B12480.82;35786 B12480.108;37647 B12480.83;39190 B12480.121;39516 B12480.84;39944 B12480.109;40097 B12480.85;39181 B12480.131;40996 B12480.94;41145 B12480.133;41267 B12480.95;41189 B12480.124;41359 B12480.96;41926 B12480.134;41978 B12480.97;42090 B12480.129;42146 B12480.98;42335 B12480.116;42400 B12480.99;42455 B12480.125;42512 B12480.100;42621 B12480.117;42741 B12480.101"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10418 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-762491) 33554432, degreeTerms% "10418 1;10419 -1;28146 -1;28787 -1;32710 -1;32960 -1;29393 -1;30070 -1;33934 -1;34198 -1;37093 -1;37396 -1;39268 -1;39607 -1;37603 -1;37698 -1;40005 -1;40202 -1;39181 -1;40996 -1;41145 -1;41267 -1;41189 -1;41359 -1;41926 -1;41978 -1;42090 -1;42146 -1;42335 -1;42400 -1;42455 -1;42512 -1;42621 -1;42741 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10419 B12480.69;28146 B12480.132;28787 B12480.86;32710 B12480.110;32960 B12480.87;29393 B12480.122;30070 B12480.88;33934 B12480.111;34198 B12480.89;37093 B12480.128;37396 B12480.90;39268 B12480.112;39607 B12480.91;37603 B12480.123;37698 B12480.92;40005 B12480.113;40202 B12480.93;39181 B12480.131;40996 B12480.94;41145 B12480.133;41267 B12480.95;41189 B12480.124;41359 B12480.96;41926 B12480.134;41978 B12480.97;42090 B12480.129;42146 B12480.98;42335 B12480.116;42400 B12480.99;42455 B12480.125;42512 B12480.100;42621 B12480.117;42741 B12480.101"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10425 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-522031) 67108864, degreeTerms% "10425 1;10431 -1;18738 -1;20504 -1;20553 -1;21302 -1;27338 -1;29416 -1;29495 -1;31931 -1;28589 -1;30025 -1;32901 -1;34106 -1;37318 -1;37648 -1;39517 -1;40098 -1;28789 -1;32961 -1;30071 -1;34199 -1;37398 -1;39609 -1;37700 -1;40204 -1;40994 -1;41266 -1;41358 -1;41977 -1;42147 -1;42401 -1;42514 -1;42742 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10431 B12480.69;18738 B12480.70;20504 B12480.71;20553 B12480.72;21302 B12480.73;27338 B12480.74;29416 B12480.75;29495 B12480.76;31931 B12480.77;28589 B12480.78;30025 B12480.79;32901 B12480.80;34106 B12480.81;37318 B12480.82;37648 B12480.83;39517 B12480.84;40098 B12480.85;28789 B12480.86;32961 B12480.87;30071 B12480.88;34199 B12480.89;37398 B12480.90;39609 B12480.91;37700 B12480.92;40204 B12480.93;40994 B12480.94;41266 B12480.95;41358 B12480.96;41977 B12480.97;42147 B12480.98;42401 B12480.99;42514 B12480.100;42742 B12480.101"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10425 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-629087) 33554432, degreeTerms% "10425 1;10430 -1;19149 -1;20504 -1;21137 -1;21302 -1;27874 -1;29416 -1;31771 -1;31931 -1;27970 -1;30025 -1;33445 -1;34106 -1;35788 -1;37648 -1;39945 -1;40098 -1;32711 -1;32961 -1;33935 -1;34199 -1;39270 -1;39609 -1;40007 -1;40204 -1;41144 -1;41266 -1;41925 -1;41977 -1;42336 -1;42401 -1;42622 -1;42742 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10430 B12480.69;19149 B12480.102;20504 B12480.71;21137 B12480.103;21302 B12480.73;27874 B12480.104;29416 B12480.75;31771 B12480.105;31931 B12480.77;27970 B12480.106;30025 B12480.79;33445 B12480.107;34106 B12480.81;35788 B12480.108;37648 B12480.83;39945 B12480.109;40098 B12480.85;32711 B12480.110;32961 B12480.87;33935 B12480.111;34199 B12480.89;39270 B12480.112;39609 B12480.91;40007 B12480.113;40204 B12480.93;41144 B12480.114;41266 B12480.95;41925 B12480.115;41977 B12480.97;42336 B12480.116;42401 B12480.99;42622 B12480.117;42742 B12480.101"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10425 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-337759) 33554432, degreeTerms% "10425 1;10429 -1;19642 -1;20553 -1;21137 -1;21302 -1;29006 -1;29495 -1;31771 -1;31931 -1;32643 -1;32901 -1;33445 -1;34106 -1;39191 -1;39517 -1;39945 -1;40098 -1;29394 -1;30071 -1;33935 -1;34199 -1;37605 -1;37700 -1;40007 -1;40204 -1;41188 -1;41358 -1;41925 -1;41977 -1;42457 -1;42514 -1;42622 -1;42742 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10429 B12480.69;19642 B12480.118;20553 B12480.72;21137 B12480.103;21302 B12480.73;29006 B12480.119;29495 B12480.76;31771 B12480.105;31931 B12480.77;32643 B12480.120;32901 B12480.80;33445 B12480.107;34106 B12480.81;39191 B12480.121;39517 B12480.84;39945 B12480.109;40098 B12480.85;29394 B12480.122;30071 B12480.88;33935 B12480.111;34199 B12480.89;37605 B12480.123;37700 B12480.92;40007 B12480.113;40204 B12480.93;41188 B12480.124;41358 B12480.96;41925 B12480.115;41977 B12480.97;42457 B12480.125;42514 B12480.100;42622 B12480.117;42742 B12480.101"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10425 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-22681) 33554432, degreeTerms% "10425 1;10428 -1;25818 -1;27338 -1;27874 -1;29416 -1;29006 -1;29495 -1;31771 -1;31931 -1;33202 -1;37318 -1;35788 -1;37648 -1;39191 -1;39517 -1;39945 -1;40098 -1;37108 -1;37398 -1;39270 -1;39609 -1;37605 -1;37700 -1;40007 -1;40204 -1;42091 -1;42147 -1;42336 -1;42401 -1;42457 -1;42514 -1;42622 -1;42742 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10428 B12480.69;25818 B12480.126;27338 B12480.74;27874 B12480.104;29416 B12480.75;29006 B12480.119;29495 B12480.76;31771 B12480.105;31931 B12480.77;33202 B12480.127;37318 B12480.82;35788 B12480.108;37648 B12480.83;39191 B12480.121;39517 B12480.84;39945 B12480.109;40098 B12480.85;37108 B12480.128;37398 B12480.90;39270 B12480.112;39609 B12480.91;37605 B12480.123;37700 B12480.92;40007 B12480.113;40204 B12480.93;42091 B12480.129;42147 B12480.98;42336 B12480.116;42401 B12480.99;42457 B12480.125;42514 B12480.100;42622 B12480.117;42742 B12480.101"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10425 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-195739) 8388608, degreeTerms% "10425 1;10427 -1;26600 -1;28589 -1;27970 -1;30025 -1;32643 -1;32901 -1;33445 -1;34106 -1;33202 -1;37318 -1;35788 -1;37648 -1;39191 -1;39517 -1;39945 -1;40098 -1;39130 -1;40994 -1;41144 -1;41266 -1;41188 -1;41358 -1;41925 -1;41977 -1;42091 -1;42147 -1;42336 -1;42401 -1;42457 -1;42514 -1;42622 -1;42742 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10427 B12480.69;26600 B12480.130;28589 B12480.78;27970 B12480.106;30025 B12480.79;32643 B12480.120;32901 B12480.80;33445 B12480.107;34106 B12480.81;33202 B12480.127;37318 B12480.82;35788 B12480.108;37648 B12480.83;39191 B12480.121;39517 B12480.84;39945 B12480.109;40098 B12480.85;39130 B12480.131;40994 B12480.94;41144 B12480.114;41266 B12480.95;41188 B12480.124;41358 B12480.96;41925 B12480.115;41977 B12480.97;42091 B12480.129;42147 B12480.98;42336 B12480.116;42401 B12480.99;42457 B12480.125;42514 B12480.100;42622 B12480.117;42742 B12480.101"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10425 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-218617) 67108864, degreeTerms% "10425 1;10426 -1;28147 -1;28789 -1;32711 -1;32961 -1;29394 -1;30071 -1;33935 -1;34199 -1;37108 -1;37398 -1;39270 -1;39609 -1;37605 -1;37700 -1;40007 -1;40204 -1;39130 -1;40994 -1;41144 -1;41266 -1;41188 -1;41358 -1;41925 -1;41977 -1;42091 -1;42147 -1;42336 -1;42401 -1;42457 -1;42514 -1;42622 -1;42742 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10426 B12480.69;28147 B12480.132;28789 B12480.86;32711 B12480.110;32961 B12480.87;29394 B12480.122;30071 B12480.88;33935 B12480.111;34199 B12480.89;37108 B12480.128;37398 B12480.90;39270 B12480.112;39609 B12480.91;37605 B12480.123;37700 B12480.92;40007 B12480.113;40204 B12480.93;39130 B12480.131;40994 B12480.94;41144 B12480.114;41266 B12480.95;41188 B12480.124;41358 B12480.96;41925 B12480.115;41977 B12480.97;42091 B12480.129;42147 B12480.98;42336 B12480.116;42401 B12480.99;42457 B12480.125;42514 B12480.100;42622 B12480.117;42742 B12480.101"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10432 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-595903) 33554432, degreeTerms% "10432 1;10438 -1;18739 -1;20505 -1;20552 -1;21303 -1;27340 -1;29417 -1;29494 -1;31932 -1;28592 -1;30028 -1;32903 -1;34108 -1;37320 -1;37649 -1;39518 -1;40099 -1;28776 -1;32959 -1;30068 -1;34197 -1;37397 -1;39608 -1;37699 -1;40203 -1;40995 -1;41268 -1;41357 -1;41979 -1;42148 -1;42402 -1;42513 -1;42743 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10438 B12480.69;18739 B12480.70;20505 B12480.71;20552 B12480.72;21303 B12480.73;27340 B12480.74;29417 B12480.75;29494 B12480.76;31932 B12480.77;28592 B12480.78;30028 B12480.79;32903 B12480.80;34108 B12480.81;37320 B12480.82;37649 B12480.83;39518 B12480.84;40099 B12480.85;28776 B12480.86;32959 B12480.87;30068 B12480.88;34197 B12480.89;37397 B12480.90;39608 B12480.91;37699 B12480.92;40203 B12480.93;40995 B12480.94;41268 B12480.95;41357 B12480.96;41979 B12480.97;42148 B12480.98;42402 B12480.99;42513 B12480.100;42743 B12480.101"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10432 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (104667) 33554432, degreeTerms% "10432 1;10437 -1;19150 -1;20505 -1;21138 -1;21303 -1;27875 -1;29417 -1;31772 -1;31932 -1;27972 -1;30028 -1;33447 -1;34108 -1;35790 -1;37649 -1;39946 -1;40099 -1;32709 -1;32959 -1;33933 -1;34197 -1;39269 -1;39608 -1;40006 -1;40203 -1;41145 -1;41268 -1;41926 -1;41979 -1;42337 -1;42402 -1;42623 -1;42743 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10437 B12480.69;19150 B12480.102;20505 B12480.71;21138 B12480.103;21303 B12480.73;27875 B12480.104;29417 B12480.75;31772 B12480.105;31932 B12480.77;27972 B12480.106;30028 B12480.79;33447 B12480.107;34108 B12480.81;35790 B12480.108;37649 B12480.83;39946 B12480.109;40099 B12480.85;32709 B12480.110;32959 B12480.87;33933 B12480.111;34197 B12480.89;39269 B12480.112;39608 B12480.91;40006 B12480.113;40203 B12480.93;41145 B12480.114;41268 B12480.95;41926 B12480.115;41979 B12480.97;42337 B12480.116;42402 B12480.99;42623 B12480.117;42743 B12480.101"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10432 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-21701) 16777216, degreeTerms% "10432 1;10436 -1;19641 -1;20552 -1;21138 -1;21303 -1;29005 -1;29494 -1;31772 -1;31932 -1;32645 -1;32903 -1;33447 -1;34108 -1;39192 -1;39518 -1;39946 -1;40099 -1;29386 -1;30068 -1;33933 -1;34197 -1;37604 -1;37699 -1;40006 -1;40203 -1;41187 -1;41357 -1;41926 -1;41979 -1;42456 -1;42513 -1;42623 -1;42743 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10436 B12480.69;19641 B12480.118;20552 B12480.72;21138 B12480.103;21303 B12480.73;29005 B12480.119;29494 B12480.76;31772 B12480.105;31932 B12480.77;32645 B12480.120;32903 B12480.80;33447 B12480.107;34108 B12480.81;39192 B12480.121;39518 B12480.84;39946 B12480.109;40099 B12480.85;29386 B12480.122;30068 B12480.88;33933 B12480.111;34197 B12480.89;37604 B12480.123;37699 B12480.92;40006 B12480.113;40203 B12480.93;41187 B12480.124;41357 B12480.96;41926 B12480.115;41979 B12480.97;42456 B12480.125;42513 B12480.100;42623 B12480.117;42743 B12480.101"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12496
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12512

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10432 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (11607) 2097152, degreeTerms% "10432 1;10435 -1;25819 -1;27340 -1;27875 -1;29417 -1;29005 -1;29494 -1;31772 -1;31932 -1;33220 -1;37320 -1;35790 -1;37649 -1;39192 -1;39518 -1;39946 -1;40099 -1;37098 -1;37397 -1;39269 -1;39608 -1;37604 -1;37699 -1;40006 -1;40203 -1;42092 -1;42148 -1;42337 -1;42402 -1;42456 -1;42513 -1;42623 -1;42743 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10435 B12480.69;25819 B12480.126;27340 B12480.74;27875 B12480.104;29417 B12480.75;29005 B12480.119;29494 B12480.76;31772 B12480.105;31932 B12480.77;33220 B12480.127;37320 B12480.82;35790 B12480.108;37649 B12480.83;39192 B12480.121;39518 B12480.84;39946 B12480.109;40099 B12480.85;37098 B12480.128;37397 B12480.90;39269 B12480.112;39608 B12480.91;37604 B12480.123;37699 B12480.92;40006 B12480.113;40203 B12480.93;42092 B12480.129;42148 B12480.98;42337 B12480.116;42402 B12480.99;42456 B12480.125;42513 B12480.100;42623 B12480.117;42743 B12480.101"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10432 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (359447) 67108864, degreeTerms% "10432 1;10434 -1;26629 -1;28592 -1;27972 -1;30028 -1;32645 -1;32903 -1;33447 -1;34108 -1;33220 -1;37320 -1;35790 -1;37649 -1;39192 -1;39518 -1;39946 -1;40099 -1;39164 -1;40995 -1;41145 -1;41268 -1;41187 -1;41357 -1;41926 -1;41979 -1;42092 -1;42148 -1;42337 -1;42402 -1;42456 -1;42513 -1;42623 -1;42743 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10434 B12480.69;26629 B12480.130;28592 B12480.78;27972 B12480.106;30028 B12480.79;32645 B12480.120;32903 B12480.80;33447 B12480.107;34108 B12480.81;33220 B12480.127;37320 B12480.82;35790 B12480.108;37649 B12480.83;39192 B12480.121;39518 B12480.84;39946 B12480.109;40099 B12480.85;39164 B12480.131;40995 B12480.94;41145 B12480.114;41268 B12480.95;41187 B12480.124;41357 B12480.96;41926 B12480.115;41979 B12480.97;42092 B12480.129;42148 B12480.98;42337 B12480.116;42402 B12480.99;42456 B12480.125;42513 B12480.100;42623 B12480.117;42743 B12480.101"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10432 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-390911) 67108864, degreeTerms% "10432 1;10433 -1;28136 -1;28776 -1;32709 -1;32959 -1;29386 -1;30068 -1;33933 -1;34197 -1;37098 -1;37397 -1;39269 -1;39608 -1;37604 -1;37699 -1;40006 -1;40203 -1;39164 -1;40995 -1;41145 -1;41268 -1;41187 -1;41357 -1;41926 -1;41979 -1;42092 -1;42148 -1;42337 -1;42402 -1;42456 -1;42513 -1;42623 -1;42743 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10433 B12480.69;28136 B12480.132;28776 B12480.86;32709 B12480.110;32959 B12480.87;29386 B12480.122;30068 B12480.88;33933 B12480.111;34197 B12480.89;37098 B12480.128;37397 B12480.90;39269 B12480.112;39608 B12480.91;37604 B12480.123;37699 B12480.92;40006 B12480.113;40203 B12480.93;39164 B12480.131;40995 B12480.94;41145 B12480.114;41268 B12480.95;41187 B12480.124;41357 B12480.96;41926 B12480.115;41979 B12480.97;42092 B12480.129;42148 B12480.98;42337 B12480.116;42402 B12480.99;42456 B12480.125;42513 B12480.100;42623 B12480.117;42743 B12480.101"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10439 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1016007) 67108864, degreeTerms% "10439 1;10445 -1;18741 -1;20506 -1;20554 -1;21304 -1;27342 -1;29418 -1;29496 -1;31933 -1;28593 -1;30025 -1;32904 -1;34109 -1;37322 -1;37648 -1;39519 -1;40101 -1;28790 -1;32962 -1;30072 -1;34200 -1;37399 -1;39610 -1;37701 -1;40205 -1;40997 -1;41270 -1;41360 -1;41981 -1;42152 -1;42407 -1;42519 -1;42744 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10445 B12480.69;18741 B12480.70;20506 B12480.71;20554 B12480.72;21304 B12480.73;27342 B12480.74;29418 B12480.75;29496 B12480.76;31933 B12480.77;28593 B12480.78;30025 B12480.135;32904 B12480.80;34109 B12480.81;37322 B12480.82;37648 B12480.136;39519 B12480.84;40101 B12480.85;28790 B12480.86;32962 B12480.87;30072 B12480.88;34200 B12480.89;37399 B12480.90;39610 B12480.91;37701 B12480.92;40205 B12480.93;40997 B12480.94;41270 B12480.95;41360 B12480.96;41981 B12480.97;42152 B12480.98;42407 B12480.99;42519 B12480.100;42744 B12480.101"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10439 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1530187) 33554432, degreeTerms% "10439 1;10444 -1;19144 -1;20506 -1;21132 -1;21304 -1;27870 -1;29418 -1;31773 -1;31933 -1;27966 -1;30025 -1;33441 -1;34109 -1;35785 -1;37648 -1;39947 -1;40101 -1;32712 -1;32962 -1;33936 -1;34200 -1;39271 -1;39610 -1;40008 -1;40205 -1;41146 -1;41270 -1;41927 -1;41981 -1;42342 -1;42407 -1;42624 -1;42744 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10444 B12480.69;19144 B12480.102;20506 B12480.71;21132 B12480.103;21304 B12480.73;27870 B12480.104;29418 B12480.75;31773 B12480.105;31933 B12480.77;27966 B12480.106;30025 B12480.135;33441 B12480.107;34109 B12480.81;35785 B12480.108;37648 B12480.136;39947 B12480.109;40101 B12480.85;32712 B12480.110;32962 B12480.87;33936 B12480.111;34200 B12480.89;39271 B12480.112;39610 B12480.91;40008 B12480.113;40205 B12480.93;41146 B12480.114;41270 B12480.95;41927 B12480.115;41981 B12480.97;42342 B12480.116;42407 B12480.99;42624 B12480.117;42744 B12480.101"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10439 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1057233) 67108864, degreeTerms% "10439 1;10443 -1;19609 -1;20554 -1;21132 -1;21304 -1;29007 -1;29496 -1;31773 -1;31933 -1;32646 -1;32904 -1;33441 -1;34109 -1;39193 -1;39519 -1;39947 -1;40101 -1;29352 -1;30072 -1;33936 -1;34200 -1;37606 -1;37701 -1;40008 -1;40205 -1;41190 -1;41360 -1;41927 -1;41981 -1;42462 -1;42519 -1;42624 -1;42744 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10443 B12480.69;19609 B12480.118;20554 B12480.72;21132 B12480.103;21304 B12480.73;29007 B12480.119;29496 B12480.76;31773 B12480.105;31933 B12480.77;32646 B12480.120;32904 B12480.80;33441 B12480.107;34109 B12480.81;39193 B12480.121;39519 B12480.84;39947 B12480.109;40101 B12480.85;29352 B12480.122;30072 B12480.88;33936 B12480.111;34200 B12480.89;37606 B12480.123;37701 B12480.92;40008 B12480.113;40205 B12480.93;41190 B12480.124;41360 B12480.96;41927 B12480.115;41981 B12480.97;42462 B12480.125;42519 B12480.100;42624 B12480.117;42744 B12480.101"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10439 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-788293) 67108864, degreeTerms% "10439 1;10442 -1;25820 -1;27342 -1;27870 -1;29418 -1;29007 -1;29496 -1;31773 -1;31933 -1;33219 -1;37322 -1;35785 -1;37648 -1;39193 -1;39519 -1;39947 -1;40101 -1;37109 -1;37399 -1;39271 -1;39610 -1;37606 -1;37701 -1;40008 -1;40205 -1;42096 -1;42152 -1;42342 -1;42407 -1;42462 -1;42519 -1;42624 -1;42744 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10442 B12480.69;25820 B12480.126;27342 B12480.74;27870 B12480.104;29418 B12480.75;29007 B12480.119;29496 B12480.76;31773 B12480.105;31933 B12480.77;33219 B12480.127;37322 B12480.82;35785 B12480.108;37648 B12480.136;39193 B12480.121;39519 B12480.84;39947 B12480.109;40101 B12480.85;37109 B12480.128;37399 B12480.90;39271 B12480.112;39610 B12480.91;37606 B12480.123;37701 B12480.92;40008 B12480.113;40205 B12480.93;42096 B12480.129;42152 B12480.98;42342 B12480.116;42407 B12480.99;42462 B12480.125;42519 B12480.100;42624 B12480.117;42744 B12480.101"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10439 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2299317) 67108864, degreeTerms% "10439 1;10441 -1;26626 -1;28593 -1;27966 -1;30025 -1;32646 -1;32904 -1;33441 -1;34109 -1;33219 -1;37322 -1;35785 -1;37648 -1;39193 -1;39519 -1;39947 -1;40101 -1;39180 -1;40997 -1;41146 -1;41270 -1;41190 -1;41360 -1;41927 -1;41981 -1;42096 -1;42152 -1;42342 -1;42407 -1;42462 -1;42519 -1;42624 -1;42744 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10441 B12480.69;26626 B12480.130;28593 B12480.78;27966 B12480.106;30025 B12480.135;32646 B12480.120;32904 B12480.80;33441 B12480.107;34109 B12480.81;33219 B12480.127;37322 B12480.82;35785 B12480.108;37648 B12480.136;39193 B12480.121;39519 B12480.84;39947 B12480.109;40101 B12480.85;39180 B12480.131;40997 B12480.94;41146 B12480.114;41270 B12480.95;41190 B12480.124;41360 B12480.96;41927 B12480.115;41981 B12480.97;42096 B12480.129;42152 B12480.98;42342 B12480.116;42407 B12480.99;42462 B12480.125;42519 B12480.100;42624 B12480.117;42744 B12480.101"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10439 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-483403) 67108864, degreeTerms% "10439 1;10440 -1;28148 -1;28790 -1;32712 -1;32962 -1;29352 -1;30072 -1;33936 -1;34200 -1;37109 -1;37399 -1;39271 -1;39610 -1;37606 -1;37701 -1;40008 -1;40205 -1;39180 -1;40997 -1;41146 -1;41270 -1;41190 -1;41360 -1;41927 -1;41981 -1;42096 -1;42152 -1;42342 -1;42407 -1;42462 -1;42519 -1;42624 -1;42744 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10440 B12480.69;28148 B12480.132;28790 B12480.86;32712 B12480.110;32962 B12480.87;29352 B12480.122;30072 B12480.88;33936 B12480.111;34200 B12480.89;37109 B12480.128;37399 B12480.90;39271 B12480.112;39610 B12480.91;37606 B12480.123;37701 B12480.92;40008 B12480.113;40205 B12480.93;39180 B12480.131;40997 B12480.94;41146 B12480.114;41270 B12480.95;41190 B12480.124;41360 B12480.96;41927 B12480.115;41981 B12480.97;42096 B12480.129;42152 B12480.98;42342 B12480.116;42407 B12480.99;42462 B12480.125;42519 B12480.100;42624 B12480.117;42744 B12480.101"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10446 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-29723) 33554432, degreeTerms% "10446 1;10452 -1;18742 -1;20507 -1;20557 -1;21305 -1;27341 -1;29419 -1;29500 -1;31934 -1;28594 -1;30026 -1;32905 -1;34111 -1;37321 -1;37646 -1;39520 -1;40102 -1;28795 -1;32966 -1;30077 -1;34206 -1;37402 -1;39614 -1;37705 -1;40210 -1;40999 -1;41271 -1;41365 -1;41982 -1;42153 -1;42408 -1;42522 -1;42745 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10452 B12480.69;18742 B12480.70;20507 B12480.71;20557 B12480.72;21305 B12480.73;27341 B12480.74;29419 B12480.75;29500 B12480.76;31934 B12480.77;28594 B12480.78;30026 B12480.135;32905 B12480.80;34111 B12480.81;37321 B12480.82;37646 B12480.136;39520 B12480.84;40102 B12480.85;28795 B12480.86;32966 B12480.87;30077 B12480.88;34206 B12480.89;37402 B12480.90;39614 B12480.91;37705 B12480.92;40210 B12480.93;40999 B12480.94;41271 B12480.95;41365 B12480.96;41982 B12480.97;42153 B12480.98;42408 B12480.99;42522 B12480.100;42745 B12480.101"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10446 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1706009) 67108864, degreeTerms% "10446 1;10451 -1;19145 -1;20507 -1;21133 -1;21305 -1;27869 -1;29419 -1;31774 -1;31934 -1;27967 -1;30026 -1;33443 -1;34111 -1;35775 -1;37646 -1;39948 -1;40102 -1;32717 -1;32966 -1;33942 -1;34206 -1;39275 -1;39614 -1;40013 -1;40210 -1;41147 -1;41271 -1;41928 -1;41982 -1;42343 -1;42408 -1;42625 -1;42745 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10451 B12480.69;19145 B12480.102;20507 B12480.71;21133 B12480.103;21305 B12480.73;27869 B12480.104;29419 B12480.75;31774 B12480.105;31934 B12480.77;27967 B12480.106;30026 B12480.135;33443 B12480.107;34111 B12480.81;35775 B12480.108;37646 B12480.136;39948 B12480.109;40102 B12480.85;32717 B12480.110;32966 B12480.87;33942 B12480.111;34206 B12480.89;39275 B12480.112;39614 B12480.91;40013 B12480.113;40210 B12480.93;41147 B12480.133;41271 B12480.95;41928 B12480.134;41982 B12480.97;42343 B12480.116;42408 B12480.99;42625 B12480.117;42745 B12480.101"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10446 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-510755) 33554432, degreeTerms% "10446 1;10450 -1;19643 -1;20557 -1;21133 -1;21305 -1;29011 -1;29500 -1;31774 -1;31934 -1;32647 -1;32905 -1;33443 -1;34111 -1;39194 -1;39520 -1;39948 -1;40102 -1;29397 -1;30077 -1;33942 -1;34206 -1;37610 -1;37705 -1;40013 -1;40210 -1;41195 -1;41365 -1;41928 -1;41982 -1;42465 -1;42522 -1;42625 -1;42745 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10450 B12480.69;19643 B12480.118;20557 B12480.72;21133 B12480.103;21305 B12480.73;29011 B12480.119;29500 B12480.76;31774 B12480.105;31934 B12480.77;32647 B12480.120;32905 B12480.80;33443 B12480.107;34111 B12480.81;39194 B12480.121;39520 B12480.84;39948 B12480.109;40102 B12480.85;29397 B12480.122;30077 B12480.88;33942 B12480.111;34206 B12480.89;37610 B12480.123;37705 B12480.92;40013 B12480.113;40210 B12480.93;41195 B12480.124;41365 B12480.96;41928 B12480.134;41982 B12480.97;42465 B12480.125;42522 B12480.100;42625 B12480.117;42745 B12480.101"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10446 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-783493) 67108864, degreeTerms% "10446 1;10449 -1;25796 -1;27341 -1;27869 -1;29419 -1;29011 -1;29500 -1;31774 -1;31934 -1;33168 -1;37321 -1;35775 -1;37646 -1;39194 -1;39520 -1;39948 -1;40102 -1;37111 -1;37402 -1;39275 -1;39614 -1;37610 -1;37705 -1;40013 -1;40210 -1;42097 -1;42153 -1;42343 -1;42408 -1;42465 -1;42522 -1;42625 -1;42745 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10449 B12480.69;25796 B12480.126;27341 B12480.74;27869 B12480.104;29419 B12480.75;29011 B12480.119;29500 B12480.76;31774 B12480.105;31934 B12480.77;33168 B12480.127;37321 B12480.82;35775 B12480.108;37646 B12480.136;39194 B12480.121;39520 B12480.84;39948 B12480.109;40102 B12480.85;37111 B12480.128;37402 B12480.90;39275 B12480.112;39614 B12480.91;37610 B12480.123;37705 B12480.92;40013 B12480.113;40210 B12480.93;42097 B12480.137;42153 B12480.98;42343 B12480.116;42408 B12480.99;42465 B12480.125;42522 B12480.100;42625 B12480.117;42745 B12480.101"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10446 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1006597) 67108864, degreeTerms% "10446 1;10448 -1;26625 -1;28594 -1;27967 -1;30026 -1;32647 -1;32905 -1;33443 -1;34111 -1;33168 -1;37321 -1;35775 -1;37646 -1;39194 -1;39520 -1;39948 -1;40102 -1;39175 -1;40999 -1;41147 -1;41271 -1;41195 -1;41365 -1;41928 -1;41982 -1;42097 -1;42153 -1;42343 -1;42408 -1;42465 -1;42522 -1;42625 -1;42745 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10448 B12480.69;26625 B12480.130;28594 B12480.78;27967 B12480.106;30026 B12480.135;32647 B12480.120;32905 B12480.80;33443 B12480.107;34111 B12480.81;33168 B12480.127;37321 B12480.82;35775 B12480.108;37646 B12480.136;39194 B12480.121;39520 B12480.84;39948 B12480.109;40102 B12480.85;39175 B12480.131;40999 B12480.94;41147 B12480.133;41271 B12480.95;41195 B12480.124;41365 B12480.96;41928 B12480.134;41982 B12480.97;42097 B12480.137;42153 B12480.98;42343 B12480.116;42408 B12480.99;42465 B12480.125;42522 B12480.100;42625 B12480.117;42745 B12480.101"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10446 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-259661) 67108864, degreeTerms% "10446 1;10447 -1;28153 -1;28795 -1;32717 -1;32966 -1;29397 -1;30077 -1;33942 -1;34206 -1;37111 -1;37402 -1;39275 -1;39614 -1;37610 -1;37705 -1;40013 -1;40210 -1;39175 -1;40999 -1;41147 -1;41271 -1;41195 -1;41365 -1;41928 -1;41982 -1;42097 -1;42153 -1;42343 -1;42408 -1;42465 -1;42522 -1;42625 -1;42745 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10447 B12480.69;28153 B12480.132;28795 B12480.86;32717 B12480.110;32966 B12480.87;29397 B12480.122;30077 B12480.88;33942 B12480.111;34206 B12480.89;37111 B12480.128;37402 B12480.90;39275 B12480.112;39614 B12480.91;37610 B12480.123;37705 B12480.92;40013 B12480.113;40210 B12480.93;39175 B12480.131;40999 B12480.94;41147 B12480.133;41271 B12480.95;41195 B12480.124;41365 B12480.96;41928 B12480.134;41982 B12480.97;42097 B12480.137;42153 B12480.98;42343 B12480.116;42408 B12480.99;42465 B12480.125;42522 B12480.100;42625 B12480.117;42745 B12480.101"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10453 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-248795) 67108864, degreeTerms% "10453 1;10459 -1;18743 -1;20508 -1;20558 -1;21306 -1;27343 -1;29421 -1;29501 -1;31935 -1;28595 -1;30028 -1;32906 -1;34112 -1;37323 -1;37649 -1;39521 -1;40103 -1;28793 -1;32965 -1;30076 -1;34205 -1;37403 -1;39615 -1;37706 -1;40211 -1;40998 -1;41272 -1;41364 -1;41983 -1;42154 -1;42409 -1;42523 -1;42746 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10459 B12480.69;18743 B12480.70;20508 B12480.71;20558 B12480.72;21306 B12480.73;27343 B12480.74;29421 B12480.75;29501 B12480.76;31935 B12480.77;28595 B12480.78;30028 B12480.135;32906 B12480.80;34112 B12480.81;37323 B12480.82;37649 B12480.136;39521 B12480.84;40103 B12480.85;28793 B12480.86;32965 B12480.87;30076 B12480.88;34205 B12480.89;37403 B12480.90;39615 B12480.91;37706 B12480.92;40211 B12480.93;40998 B12480.94;41272 B12480.95;41364 B12480.96;41983 B12480.97;42154 B12480.98;42409 B12480.99;42523 B12480.100;42746 B12480.101"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12512
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12528

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10453 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-213915) 16777216, degreeTerms% "10453 1;10458 -1;19146 -1;20508 -1;21135 -1;21306 -1;27872 -1;29421 -1;31776 -1;31935 -1;27969 -1;30028 -1;33444 -1;34112 -1;35784 -1;37649 -1;39949 -1;40103 -1;32715 -1;32965 -1;33941 -1;34205 -1;39276 -1;39615 -1;40014 -1;40211 -1;41147 -1;41272 -1;41928 -1;41983 -1;42344 -1;42409 -1;42626 -1;42746 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10458 B12480.69;19146 B12480.102;20508 B12480.71;21135 B12480.103;21306 B12480.73;27872 B12480.104;29421 B12480.75;31776 B12480.105;31935 B12480.77;27969 B12480.106;30028 B12480.135;33444 B12480.107;34112 B12480.81;35784 B12480.108;37649 B12480.136;39949 B12480.109;40103 B12480.85;32715 B12480.110;32965 B12480.87;33941 B12480.111;34205 B12480.89;39276 B12480.112;39615 B12480.91;40014 B12480.113;40211 B12480.93;41147 B12480.114;41272 B12480.95;41928 B12480.115;41983 B12480.97;42344 B12480.116;42409 B12480.99;42626 B12480.117;42746 B12480.101"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10453 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1277081) 67108864, degreeTerms% "10453 1;10457 -1;19644 -1;20558 -1;21135 -1;21306 -1;29012 -1;29501 -1;31776 -1;31935 -1;32648 -1;32906 -1;33444 -1;34112 -1;39195 -1;39521 -1;39949 -1;40103 -1;29395 -1;30076 -1;33941 -1;34205 -1;37611 -1;37706 -1;40014 -1;40211 -1;41194 -1;41364 -1;41928 -1;41983 -1;42466 -1;42523 -1;42626 -1;42746 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10457 B12480.69;19644 B12480.118;20558 B12480.72;21135 B12480.103;21306 B12480.73;29012 B12480.119;29501 B12480.76;31776 B12480.105;31935 B12480.77;32648 B12480.120;32906 B12480.80;33444 B12480.107;34112 B12480.81;39195 B12480.121;39521 B12480.84;39949 B12480.109;40103 B12480.85;29395 B12480.122;30076 B12480.88;33941 B12480.111;34205 B12480.89;37611 B12480.123;37706 B12480.92;40014 B12480.113;40211 B12480.93;41194 B12480.124;41364 B12480.96;41928 B12480.115;41983 B12480.97;42466 B12480.125;42523 B12480.100;42626 B12480.117;42746 B12480.101"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10453 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-647989) 33554432, degreeTerms% "10453 1;10456 -1;25821 -1;27343 -1;27872 -1;29421 -1;29012 -1;29501 -1;31776 -1;31935 -1;33218 -1;37323 -1;35784 -1;37649 -1;39195 -1;39521 -1;39949 -1;40103 -1;37113 -1;37403 -1;39276 -1;39615 -1;37611 -1;37706 -1;40014 -1;40211 -1;42098 -1;42154 -1;42344 -1;42409 -1;42466 -1;42523 -1;42626 -1;42746 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10456 B12480.69;25821 B12480.126;27343 B12480.74;27872 B12480.104;29421 B12480.75;29012 B12480.119;29501 B12480.76;31776 B12480.105;31935 B12480.77;33218 B12480.127;37323 B12480.82;35784 B12480.108;37649 B12480.136;39195 B12480.121;39521 B12480.84;39949 B12480.109;40103 B12480.85;37113 B12480.128;37403 B12480.90;39276 B12480.112;39615 B12480.91;37611 B12480.123;37706 B12480.92;40014 B12480.113;40211 B12480.93;42098 B12480.129;42154 B12480.98;42344 B12480.116;42409 B12480.99;42466 B12480.125;42523 B12480.100;42626 B12480.117;42746 B12480.101"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10453 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1816315) 67108864, degreeTerms% "10453 1;10455 -1;26627 -1;28595 -1;27969 -1;30028 -1;32648 -1;32906 -1;33444 -1;34112 -1;33218 -1;37323 -1;35784 -1;37649 -1;39195 -1;39521 -1;39949 -1;40103 -1;39157 -1;40998 -1;41147 -1;41272 -1;41194 -1;41364 -1;41928 -1;41983 -1;42098 -1;42154 -1;42344 -1;42409 -1;42466 -1;42523 -1;42626 -1;42746 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10455 B12480.69;26627 B12480.130;28595 B12480.78;27969 B12480.106;30028 B12480.135;32648 B12480.120;32906 B12480.80;33444 B12480.107;34112 B12480.81;33218 B12480.127;37323 B12480.82;35784 B12480.108;37649 B12480.136;39195 B12480.121;39521 B12480.84;39949 B12480.109;40103 B12480.85;39157 B12480.131;40998 B12480.94;41147 B12480.114;41272 B12480.95;41194 B12480.124;41364 B12480.96;41928 B12480.115;41983 B12480.97;42098 B12480.129;42154 B12480.98;42344 B12480.116;42409 B12480.99;42466 B12480.125;42523 B12480.100;42626 B12480.117;42746 B12480.101"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10453 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1638887) 67108864, degreeTerms% "10453 1;10454 -1;28151 -1;28793 -1;32715 -1;32965 -1;29395 -1;30076 -1;33941 -1;34205 -1;37113 -1;37403 -1;39276 -1;39615 -1;37611 -1;37706 -1;40014 -1;40211 -1;39157 -1;40998 -1;41147 -1;41272 -1;41194 -1;41364 -1;41928 -1;41983 -1;42098 -1;42154 -1;42344 -1;42409 -1;42466 -1;42523 -1;42626 -1;42746 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10454 B12480.69;28151 B12480.132;28793 B12480.86;32715 B12480.110;32965 B12480.87;29395 B12480.122;30076 B12480.88;33941 B12480.111;34205 B12480.89;37113 B12480.128;37403 B12480.90;39276 B12480.112;39615 B12480.91;37611 B12480.123;37706 B12480.92;40014 B12480.113;40211 B12480.93;39157 B12480.131;40998 B12480.94;41147 B12480.114;41272 B12480.95;41194 B12480.124;41364 B12480.96;41928 B12480.115;41983 B12480.97;42098 B12480.129;42154 B12480.98;42344 B12480.116;42409 B12480.99;42466 B12480.125;42523 B12480.100;42626 B12480.117;42746 B12480.101"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10460 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-23663) 67108864, degreeTerms% "10460 1;10466 -1;18744 -1;20509 -1;20555 -1;21307 -1;27344 -1;29422 -1;29497 -1;31936 -1;28598 -1;30030 -1;32908 -1;34115 -1;37324 -1;37651 -1;39523 -1;40107 -1;28791 -1;32963 -1;30074 -1;34202 -1;37400 -1;39611 -1;37703 -1;40207 -1;41001 -1;41276 -1;41363 -1;41988 -1;42155 -1;42410 -1;42520 -1;42747 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10466 B12480.69;18744 B12480.70;20509 B12480.71;20555 B12480.72;21307 B12480.73;27344 B12480.74;29422 B12480.75;29497 B12480.76;31936 B12480.77;28598 B12480.78;30030 B12480.79;32908 B12480.80;34115 B12480.81;37324 B12480.82;37651 B12480.136;39523 B12480.84;40107 B12480.85;28791 B12480.86;32963 B12480.87;30074 B12480.88;34202 B12480.89;37400 B12480.90;39611 B12480.91;37703 B12480.92;40207 B12480.93;41001 B12480.94;41276 B12480.95;41363 B12480.96;41988 B12480.97;42155 B12480.98;42410 B12480.99;42520 B12480.100;42747 B12480.101"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10460 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1768295) 67108864, degreeTerms% "10460 1;10465 -1;19151 -1;20509 -1;21139 -1;21307 -1;27876 -1;29422 -1;31777 -1;31936 -1;27975 -1;30030 -1;33450 -1;34115 -1;35787 -1;37651 -1;39951 -1;40107 -1;32713 -1;32963 -1;33938 -1;34202 -1;39272 -1;39611 -1;40010 -1;40207 -1;41149 -1;41276 -1;41931 -1;41988 -1;42345 -1;42410 -1;42627 -1;42747 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10465 B12480.69;19151 B12480.102;20509 B12480.71;21139 B12480.103;21307 B12480.73;27876 B12480.104;29422 B12480.75;31777 B12480.105;31936 B12480.77;27975 B12480.106;30030 B12480.79;33450 B12480.107;34115 B12480.81;35787 B12480.108;37651 B12480.136;39951 B12480.109;40107 B12480.85;32713 B12480.110;32963 B12480.87;33938 B12480.111;34202 B12480.89;39272 B12480.112;39611 B12480.91;40010 B12480.113;40207 B12480.93;41149 B12480.114;41276 B12480.95;41931 B12480.115;41988 B12480.97;42345 B12480.116;42410 B12480.99;42627 B12480.117;42747 B12480.101"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10460 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (158943) 33554432, degreeTerms% "10460 1;10464 -1;19618 -1;20555 -1;21139 -1;21307 -1;29008 -1;29497 -1;31777 -1;31936 -1;32651 -1;32908 -1;33450 -1;34115 -1;39197 -1;39523 -1;39951 -1;40107 -1;29362 -1;30074 -1;33938 -1;34202 -1;37608 -1;37703 -1;40010 -1;40207 -1;41193 -1;41363 -1;41931 -1;41988 -1;42463 -1;42520 -1;42627 -1;42747 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10464 B12480.69;19618 B12480.118;20555 B12480.72;21139 B12480.103;21307 B12480.73;29008 B12480.119;29497 B12480.76;31777 B12480.105;31936 B12480.77;32651 B12480.120;32908 B12480.80;33450 B12480.107;34115 B12480.81;39197 B12480.121;39523 B12480.84;39951 B12480.109;40107 B12480.85;29362 B12480.122;30074 B12480.88;33938 B12480.111;34202 B12480.89;37608 B12480.123;37703 B12480.92;40010 B12480.113;40207 B12480.93;41193 B12480.124;41363 B12480.96;41931 B12480.115;41988 B12480.97;42463 B12480.125;42520 B12480.100;42627 B12480.117;42747 B12480.101"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10460 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-182747) 16777216, degreeTerms% "10460 1;10463 -1;25804 -1;27344 -1;27876 -1;29422 -1;29008 -1;29497 -1;31777 -1;31936 -1;33187 -1;37324 -1;35787 -1;37651 -1;39197 -1;39523 -1;39951 -1;40107 -1;37103 -1;37400 -1;39272 -1;39611 -1;37608 -1;37703 -1;40010 -1;40207 -1;42099 -1;42155 -1;42345 -1;42410 -1;42463 -1;42520 -1;42627 -1;42747 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10463 B12480.69;25804 B12480.126;27344 B12480.74;27876 B12480.104;29422 B12480.75;29008 B12480.119;29497 B12480.76;31777 B12480.105;31936 B12480.77;33187 B12480.127;37324 B12480.82;35787 B12480.108;37651 B12480.136;39197 B12480.121;39523 B12480.84;39951 B12480.109;40107 B12480.85;37103 B12480.138;37400 B12480.90;39272 B12480.112;39611 B12480.91;37608 B12480.123;37703 B12480.92;40010 B12480.113;40207 B12480.93;42099 B12480.129;42155 B12480.98;42345 B12480.116;42410 B12480.99;42463 B12480.125;42520 B12480.100;42627 B12480.117;42747 B12480.101"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10460 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2153317) 67108864, degreeTerms% "10460 1;10462 -1;26630 -1;28598 -1;27975 -1;30030 -1;32651 -1;32908 -1;33450 -1;34115 -1;33187 -1;37324 -1;35787 -1;37651 -1;39197 -1;39523 -1;39951 -1;40107 -1;39182 -1;41001 -1;41149 -1;41276 -1;41193 -1;41363 -1;41931 -1;41988 -1;42099 -1;42155 -1;42345 -1;42410 -1;42463 -1;42520 -1;42627 -1;42747 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10462 B12480.69;26630 B12480.130;28598 B12480.78;27975 B12480.106;30030 B12480.79;32651 B12480.120;32908 B12480.80;33450 B12480.107;34115 B12480.81;33187 B12480.127;37324 B12480.82;35787 B12480.108;37651 B12480.136;39197 B12480.121;39523 B12480.84;39951 B12480.109;40107 B12480.85;39182 B12480.131;41001 B12480.94;41149 B12480.114;41276 B12480.95;41193 B12480.124;41363 B12480.96;41931 B12480.115;41988 B12480.97;42099 B12480.129;42155 B12480.98;42345 B12480.116;42410 B12480.99;42463 B12480.125;42520 B12480.100;42627 B12480.117;42747 B12480.101"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10460 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-312259) 16777216, degreeTerms% "10460 1;10461 -1;28149 -1;28791 -1;32713 -1;32963 -1;29362 -1;30074 -1;33938 -1;34202 -1;37103 -1;37400 -1;39272 -1;39611 -1;37608 -1;37703 -1;40010 -1;40207 -1;39182 -1;41001 -1;41149 -1;41276 -1;41193 -1;41363 -1;41931 -1;41988 -1;42099 -1;42155 -1;42345 -1;42410 -1;42463 -1;42520 -1;42627 -1;42747 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10461 B12480.69;28149 B12480.132;28791 B12480.86;32713 B12480.110;32963 B12480.87;29362 B12480.122;30074 B12480.88;33938 B12480.111;34202 B12480.89;37103 B12480.138;37400 B12480.90;39272 B12480.112;39611 B12480.91;37608 B12480.123;37703 B12480.92;40010 B12480.113;40207 B12480.93;39182 B12480.131;41001 B12480.94;41149 B12480.114;41276 B12480.95;41193 B12480.124;41363 B12480.96;41931 B12480.115;41988 B12480.97;42099 B12480.129;42155 B12480.98;42345 B12480.116;42410 B12480.99;42463 B12480.125;42520 B12480.100;42627 B12480.117;42747 B12480.101"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10467 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-459733) 16777216, degreeTerms% "10467 1;10473 -1;18745 -1;20510 -1;20556 -1;21308 -1;27346 -1;29423 -1;29499 -1;31937 -1;28596 -1;30029 -1;32907 -1;34114 -1;37326 -1;37652 -1;39524 -1;40108 -1;28792 -1;32964 -1;30075 -1;34203 -1;37401 -1;39612 -1;37704 -1;40208 -1;41000 -1;41275 -1;41362 -1;41987 -1;42156 -1;42411 -1;42521 -1;42748 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10473 B12480.69;18745 B12480.70;20510 B12480.71;20556 B12480.72;21308 B12480.73;27346 B12480.74;29423 B12480.75;29499 B12480.76;31937 B12480.77;28596 B12480.78;30029 B12480.79;32907 B12480.80;34114 B12480.81;37326 B12480.82;37652 B12480.83;39524 B12480.84;40108 B12480.85;28792 B12480.86;32964 B12480.87;30075 B12480.88;34203 B12480.89;37401 B12480.90;39612 B12480.91;37704 B12480.92;40208 B12480.93;41000 B12480.94;41275 B12480.95;41362 B12480.96;41987 B12480.97;42156 B12480.98;42411 B12480.99;42521 B12480.100;42748 B12480.101"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10467 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1117551) 67108864, degreeTerms% "10467 1;10472 -1;19152 -1;20510 -1;21140 -1;21308 -1;27878 -1;29423 -1;31779 -1;31937 -1;27973 -1;30029 -1;33448 -1;34114 -1;35789 -1;37652 -1;39952 -1;40108 -1;32714 -1;32964 -1;33939 -1;34203 -1;39273 -1;39612 -1;40011 -1;40208 -1;41148 -1;41275 -1;41930 -1;41987 -1;42346 -1;42411 -1;42628 -1;42748 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10472 B12480.69;19152 B12480.102;20510 B12480.71;21140 B12480.103;21308 B12480.73;27878 B12480.104;29423 B12480.75;31779 B12480.105;31937 B12480.77;27973 B12480.106;30029 B12480.79;33448 B12480.107;34114 B12480.81;35789 B12480.108;37652 B12480.83;39952 B12480.109;40108 B12480.85;32714 B12480.110;32964 B12480.87;33939 B12480.111;34203 B12480.89;39273 B12480.112;39612 B12480.91;40011 B12480.113;40208 B12480.93;41148 B12480.114;41275 B12480.95;41930 B12480.115;41987 B12480.97;42346 B12480.116;42411 B12480.99;42628 B12480.117;42748 B12480.101"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10467 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-138691) 4194304, degreeTerms% "10467 1;10471 -1;19626 -1;20556 -1;21140 -1;21308 -1;29010 -1;29499 -1;31779 -1;31937 -1;32649 -1;32907 -1;33448 -1;34114 -1;39198 -1;39524 -1;39952 -1;40108 -1;29379 -1;30075 -1;33939 -1;34203 -1;37609 -1;37704 -1;40011 -1;40208 -1;41192 -1;41362 -1;41930 -1;41987 -1;42464 -1;42521 -1;42628 -1;42748 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10471 B12480.69;19626 B12480.118;20556 B12480.72;21140 B12480.103;21308 B12480.73;29010 B12480.119;29499 B12480.76;31779 B12480.105;31937 B12480.77;32649 B12480.120;32907 B12480.80;33448 B12480.107;34114 B12480.81;39198 B12480.121;39524 B12480.84;39952 B12480.109;40108 B12480.85;29379 B12480.122;30075 B12480.88;33939 B12480.111;34203 B12480.89;37609 B12480.123;37704 B12480.92;40011 B12480.113;40208 B12480.93;41192 B12480.124;41362 B12480.96;41930 B12480.115;41987 B12480.97;42464 B12480.125;42521 B12480.100;42628 B12480.117;42748 B12480.101"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10467 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (5965) 2097152, degreeTerms% "10467 1;10470 -1;25822 -1;27346 -1;27878 -1;29423 -1;29010 -1;29499 -1;31779 -1;31937 -1;33208 -1;37326 -1;35789 -1;37652 -1;39198 -1;39524 -1;39952 -1;40108 -1;37110 -1;37401 -1;39273 -1;39612 -1;37609 -1;37704 -1;40011 -1;40208 -1;42100 -1;42156 -1;42346 -1;42411 -1;42464 -1;42521 -1;42628 -1;42748 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10470 B12480.69;25822 B12480.126;27346 B12480.74;27878 B12480.104;29423 B12480.75;29010 B12480.119;29499 B12480.76;31779 B12480.105;31937 B12480.77;33208 B12480.127;37326 B12480.82;35789 B12480.108;37652 B12480.83;39198 B12480.121;39524 B12480.84;39952 B12480.109;40108 B12480.85;37110 B12480.128;37401 B12480.90;39273 B12480.112;39612 B12480.91;37609 B12480.123;37704 B12480.92;40011 B12480.113;40208 B12480.93;42100 B12480.129;42156 B12480.98;42346 B12480.116;42411 B12480.99;42464 B12480.125;42521 B12480.100;42628 B12480.117;42748 B12480.101"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1917, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10467 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-652147) 67108864, degreeTerms% "10467 1;10469 -1;26609 -1;28596 -1;27973 -1;30029 -1;32649 -1;32907 -1;33448 -1;34114 -1;33208 -1;37326 -1;35789 -1;37652 -1;39198 -1;39524 -1;39952 -1;40108 -1;39140 -1;41000 -1;41148 -1;41275 -1;41192 -1;41362 -1;41930 -1;41987 -1;42100 -1;42156 -1;42346 -1;42411 -1;42464 -1;42521 -1;42628 -1;42748 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10469 B12480.69;26609 B12480.130;28596 B12480.78;27973 B12480.106;30029 B12480.79;32649 B12480.120;32907 B12480.80;33448 B12480.107;34114 B12480.81;33208 B12480.127;37326 B12480.82;35789 B12480.108;37652 B12480.83;39198 B12480.121;39524 B12480.84;39952 B12480.109;40108 B12480.85;39140 B12480.131;41000 B12480.94;41148 B12480.114;41275 B12480.95;41192 B12480.124;41362 B12480.96;41930 B12480.115;41987 B12480.97;42100 B12480.129;42156 B12480.98;42346 B12480.116;42411 B12480.99;42464 B12480.125;42521 B12480.100;42628 B12480.117;42748 B12480.101"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12528
end
end
