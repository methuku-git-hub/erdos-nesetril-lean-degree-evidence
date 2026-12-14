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
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskMoves.Rows15936
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P025
public import ENReplay.Keys.P039
public import ENReplay.Keys.P041
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P049
public import ENReplay.Keys.P052
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P070
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072
public import ENReplay.Keys.P073
public import ENReplay.Keys.P075

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows15936

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13682 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1013639) 67108864, degreeTerms% "13682 1;13685 -1;25921 -1;29274 -2;33987 -1;33240 -2;36038 -2;39049 -2;40113 -2;44189 -1;44414 -2;44646 -1;37396 -1;41590 -2;45372 -1;42146 -2;42958 -2;46204 -2;46275 -2;46638 -1;46738 -2;46834 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13685 B15936.0;25921 B15936.1;29274 B15936.2;29274 B15936.3;33987 B15936.4;33240 B15936.5;36038 B15936.6;39049 B15936.7;40113 B15936.8;33240 B15936.9;39049 B15936.10;36038 B15936.11;40113 B15936.12;44189 B15936.13;44414 B15936.14;44414 B15936.15;44646 B15936.16;37396 B15936.17;41590 B15936.18;41590 B15936.19;45372 B15936.20;42146 B15936.21;42958 B15936.22;46204 B15936.23;46275 B15936.24;42146 B15936.25;46204 B15936.26;42958 B15936.27;46275 B15936.28;46638 B15936.29;46738 B15936.30;46738 B15936.31;46834 B15936.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13682 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (5177) 67108864, degreeTerms% "13682 1;13684 -1;26887 -1;29511 -1;31487 -1;34122 -1;33240 -1;36038 -1;39049 -1;40113 -1;38737 -1;39543 -2;40674 -1;44189 -1;44414 -2;44646 -1;39502 -1;41646 -1;45304 -1;45488 -1;42146 -1;42958 -1;46204 -1;46275 -1;46381 -1;46415 -2;46589 -1;46638 -1;46738 -2;46834 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13684 B15936.33;26887 B15936.34;29511 B15936.35;31487 B15936.36;34122 B15936.37;33240 B15936.5;36038 B15936.6;39049 B15936.7;40113 B15936.8;38737 B15936.38;39543 B15936.39;39543 B15936.40;40674 B15936.41;44189 B15936.13;44414 B15936.14;44414 B15936.15;44646 B15936.16;39502 B15936.42;41646 B15936.43;45304 B15936.44;45488 B15936.45;42146 B15936.21;42958 B15936.22;46204 B15936.23;46275 B15936.24;46381 B15936.46;46415 B15936.47;46415 B15936.48;46589 B15936.49;46638 B15936.29;46738 B15936.30;46738 B15936.31;46834 B15936.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13682 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (5177) 67108864, degreeTerms% "13682 1;13684 -1;26887 -1;31487 -1;29511 -1;34122 -1;33240 -1;39049 -1;36038 -1;40113 -1;38737 -1;39543 -2;40674 -1;44189 -1;44414 -2;44646 -1;39502 -1;45304 -1;41646 -1;45488 -1;42146 -1;46204 -1;42958 -1;46275 -1;46381 -1;46415 -2;46589 -1;46638 -1;46738 -2;46834 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13684 B15936.33;26887 B15936.34;29511 B15936.35;31487 B15936.36;34122 B15936.37;33240 B15936.5;36038 B15936.6;39049 B15936.7;40113 B15936.8;38737 B15936.38;39543 B15936.39;39543 B15936.40;40674 B15936.41;44189 B15936.13;44414 B15936.14;44414 B15936.15;44646 B15936.16;39502 B15936.42;41646 B15936.43;45304 B15936.44;45488 B15936.45;42146 B15936.21;42958 B15936.22;46204 B15936.23;46275 B15936.24;46381 B15936.46;46415 B15936.47;46415 B15936.48;46589 B15936.49;46638 B15936.29;46738 B15936.30;46738 B15936.31;46834 B15936.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13682 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-304801) 16777216, degreeTerms% "13682 1;13683 -1;36798 -1;38551 -2;44947 -1;37396 -1;41590 -2;45372 -1;39502 -2;41646 -2;45304 -2;45488 -2;42146 -2;42958 -2;46204 -2;46275 -2;46381 -1;46415 -2;46589 -1;46638 -1;46738 -2;46834 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13683 B15936.0;36798 B15936.50;38551 B15936.51;38551 B15936.52;44947 B15936.53;37396 B15936.17;41590 B15936.18;41590 B15936.19;45372 B15936.20;39502 B15936.42;41646 B15936.43;45304 B15936.44;45488 B15936.45;42146 B15936.21;42958 B15936.22;46204 B15936.23;46275 B15936.24;39502 B15936.54;45304 B15936.55;41646 B15936.56;45488 B15936.57;42146 B15936.25;46204 B15936.26;42958 B15936.27;46275 B15936.28;46381 B15936.46;46415 B15936.47;46415 B15936.48;46589 B15936.49;46638 B15936.29;46738 B15936.30;46738 B15936.31;46834 B15936.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13687 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-699407) 67108864, degreeTerms% "13687 1;13693 -1;23026 -1;23993 -1;29278 -1;33988 -1;29507 -1;34121 -1;36040 -1;40114 -1;31488 -1;34133 -1;39050 -1;40136 -1;39542 -1;40666 -1;44415 -1;44648 -1;38553 -1;44948 -1;41593 -1;45373 -1;41643 -1;45487 -1;42960 -1;46276 -1;45331 -1;45499 -1;46216 -1;46284 -1;46414 -1;46587 -1;46739 -1;46835 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13693 B15936.0;23026 B15936.58;23993 B15936.59;29278 B15936.2;33988 B15936.4;29507 B15936.35;34121 B15936.37;36040 B15936.6;40114 B15936.8;31488 B15936.60;34133 B15936.61;39050 B15936.10;40136 B15936.12;39542 B15936.39;40666 B15936.62;44415 B15936.14;44648 B15936.16;38553 B15936.51;44948 B15936.53;41593 B15936.63;45373 B15936.20;41643 B15936.43;45487 B15936.45;42960 B15936.22;46276 B15936.24;45331 B15936.55;45499 B15936.57;46216 B15936.64;46284 B15936.28;46414 B15936.47;46587 B15936.65;46739 B15936.30;46835 B15936.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13687 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-186025) 16777216, degreeTerms% "13687 1;13692 -1;23034 -1;23993 -1;29295 -1;33988 -1;31481 -1;34121 -1;39060 -1;40114 -1;29521 -1;34133 -1;36063 -1;40136 -1;39532 -1;40666 -1;44424 -1;44648 -1;38570 -1;44948 -1;41611 -1;45373 -1;45301 -1;45487 -1;46207 -1;46276 -1;41688 -1;45499 -1;42986 -1;46284 -1;46412 -1;46587 -1;46746 -1;46835 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13692 B15936.0;23034 B15936.66;23993 B15936.59;29295 B15936.3;33988 B15936.4;31481 B15936.67;34121 B15936.37;39060 B15936.7;40114 B15936.8;29521 B15936.68;34133 B15936.61;36063 B15936.11;40136 B15936.12;39532 B15936.40;40666 B15936.62;44424 B15936.15;44648 B15936.16;38570 B15936.52;44948 B15936.53;41611 B15936.19;45373 B15936.20;45301 B15936.44;45487 B15936.45;46207 B15936.23;46276 B15936.24;41688 B15936.56;45499 B15936.57;42986 B15936.27;46284 B15936.28;46412 B15936.69;46587 B15936.65;46746 B15936.31;46835 B15936.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13687 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-140971) 33554432, degreeTerms% "13687 1;13691 -1;25928 -1;29278 -1;29295 -1;33988 -1;33243 -1;36040 -1;39060 -1;40114 -1;33258 -1;39050 -1;36063 -1;40136 -1;44190 -1;44415 -1;44424 -1;44648 -1;37404 -1;41593 -1;41611 -1;45373 -1;42149 -1;42960 -1;46207 -1;46276 -1;42165 -1;46216 -1;42986 -1;46284 -1;46639 -1;46739 -1;46746 -1;46835 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13691 B15936.0;25928 B15936.1;29278 B15936.2;29295 B15936.3;33988 B15936.4;33243 B15936.5;36040 B15936.6;39060 B15936.7;40114 B15936.8;33258 B15936.9;39050 B15936.10;36063 B15936.11;40136 B15936.12;44190 B15936.13;44415 B15936.14;44424 B15936.15;44648 B15936.16;37404 B15936.17;41593 B15936.63;41611 B15936.19;45373 B15936.20;42149 B15936.21;42960 B15936.22;46207 B15936.23;46276 B15936.24;42165 B15936.25;46216 B15936.64;42986 B15936.27;46284 B15936.28;46639 B15936.29;46739 B15936.30;46746 B15936.31;46835 B15936.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13687 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-503985) 33554432, degreeTerms% "13687 1;13690 -1;26844 -1;29507 -1;31481 -1;34121 -1;33243 -1;36040 -1;39060 -1;40114 -1;38733 -1;39542 -1;39532 -1;40666 -1;44190 -1;44415 -1;44424 -1;44648 -1;39454 -1;41643 -1;45301 -1;45487 -1;42149 -1;42960 -1;46207 -1;46276 -1;46376 -1;46414 -1;46412 -1;46587 -1;46639 -1;46739 -1;46746 -1;46835 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13690 B15936.0;26844 B15936.34;29507 B15936.35;31481 B15936.67;34121 B15936.37;33243 B15936.5;36040 B15936.6;39060 B15936.7;40114 B15936.8;38733 B15936.70;39542 B15936.39;39532 B15936.40;40666 B15936.62;44190 B15936.13;44415 B15936.14;44424 B15936.15;44648 B15936.16;39454 B15936.42;41643 B15936.43;45301 B15936.44;45487 B15936.45;42149 B15936.21;42960 B15936.22;46207 B15936.23;46276 B15936.24;46376 B15936.71;46414 B15936.47;46412 B15936.69;46587 B15936.65;46639 B15936.29;46739 B15936.30;46746 B15936.31;46835 B15936.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13687 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-813239) 67108864, degreeTerms% "13687 1;13689 -1;26892 -1;31488 -1;29521 -1;34133 -1;33258 -1;39050 -1;36063 -1;40136 -1;38733 -1;39542 -1;39532 -1;40666 -1;44190 -1;44415 -1;44424 -1;44648 -1;39509 -1;45331 -1;41688 -1;45499 -1;42165 -1;46216 -1;42986 -1;46284 -1;46376 -1;46414 -1;46412 -1;46587 -1;46639 -1;46739 -1;46746 -1;46835 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13689 B15936.0;26892 B15936.72;31488 B15936.60;29521 B15936.68;34133 B15936.61;33258 B15936.9;39050 B15936.10;36063 B15936.11;40136 B15936.12;38733 B15936.70;39542 B15936.39;39532 B15936.40;40666 B15936.62;44190 B15936.13;44415 B15936.14;44424 B15936.15;44648 B15936.16;39509 B15936.54;45331 B15936.55;41688 B15936.56;45499 B15936.57;42165 B15936.25;46216 B15936.64;42986 B15936.27;46284 B15936.28;46376 B15936.71;46414 B15936.47;46412 B15936.69;46587 B15936.65;46639 B15936.29;46739 B15936.30;46746 B15936.31;46835 B15936.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13687 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-742711) 67108864, degreeTerms% "13687 1;13688 -1;36802 -1;38553 -1;38570 -1;44948 -1;37404 -1;41593 -1;41611 -1;45373 -1;39454 -1;41643 -1;45301 -1;45487 -1;42149 -1;42960 -1;46207 -1;46276 -1;39509 -1;45331 -1;41688 -1;45499 -1;42165 -1;46216 -1;42986 -1;46284 -1;46376 -1;46414 -1;46412 -1;46587 -1;46639 -1;46739 -1;46746 -1;46835 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13688 B15936.0;36802 B15936.50;38553 B15936.51;38570 B15936.52;44948 B15936.53;37404 B15936.17;41593 B15936.63;41611 B15936.19;45373 B15936.20;39454 B15936.42;41643 B15936.43;45301 B15936.44;45487 B15936.45;42149 B15936.21;42960 B15936.22;46207 B15936.23;46276 B15936.24;39509 B15936.54;45331 B15936.55;41688 B15936.56;45499 B15936.57;42165 B15936.25;46216 B15936.64;42986 B15936.27;46284 B15936.28;46376 B15936.71;46414 B15936.47;46412 B15936.69;46587 B15936.65;46639 B15936.29;46739 B15936.30;46746 B15936.31;46835 B15936.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13694 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-391097) 33554432, degreeTerms% "13694 1;13700 -1;23027 -1;23994 -1;29279 -1;33990 -1;29512 -1;34124 -1;36042 -1;40116 -1;31489 -1;34152 -1;39051 -1;40146 -1;39544 -1;40676 -1;44416 -1;44649 -1;38548 -1;44938 -1;41593 -1;45374 -1;41648 -1;45489 -1;42962 -1;46277 -1;45324 -1;45509 -1;46216 -1;46292 -1;46416 -1;46590 -1;46740 -1;46836 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13700 B15936.0;23027 B15936.58;23994 B15936.59;29279 B15936.2;33990 B15936.4;29512 B15936.35;34124 B15936.37;36042 B15936.6;40116 B15936.8;31489 B15936.60;34152 B15936.61;39051 B15936.10;40146 B15936.12;39544 B15936.39;40676 B15936.41;44416 B15936.14;44649 B15936.16;38548 B15936.51;44938 B15936.73;41593 B15936.18;45374 B15936.20;41648 B15936.43;45489 B15936.45;42962 B15936.22;46277 B15936.24;45324 B15936.55;45509 B15936.57;46216 B15936.26;46292 B15936.28;46416 B15936.47;46590 B15936.49;46740 B15936.30;46836 B15936.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13694 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-625637) 67108864, degreeTerms% "13694 1;13699 -1;23042 -1;23994 -1;29304 -1;33990 -1;31496 -1;34124 -1;39079 -1;40116 -1;29530 -1;34152 -1;36055 -1;40146 -1;39562 -1;40676 -1;44434 -1;44649 -1;38540 -1;44938 -1;41600 -1;45374 -1;45307 -1;45489 -1;46211 -1;46277 -1;41658 -1;45509 -1;42967 -1;46292 -1;46422 -1;46590 -1;46753 -1;46836 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13699 B15936.0;23042 B15936.66;23994 B15936.59;29304 B15936.3;33990 B15936.4;31496 B15936.67;34124 B15936.37;39079 B15936.7;40116 B15936.8;29530 B15936.68;34152 B15936.61;36055 B15936.11;40146 B15936.12;39562 B15936.40;40676 B15936.41;44434 B15936.15;44649 B15936.16;38540 B15936.52;44938 B15936.73;41600 B15936.74;45374 B15936.20;45307 B15936.44;45489 B15936.45;46211 B15936.23;46277 B15936.24;41658 B15936.56;45509 B15936.57;42967 B15936.27;46292 B15936.28;46422 B15936.69;46590 B15936.49;46753 B15936.31;46836 B15936.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13694 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-591467) 67108864, degreeTerms% "13694 1;13698 -1;25929 -1;29279 -1;29304 -1;33990 -1;33249 -1;36042 -1;39079 -1;40116 -1;33257 -1;39051 -1;36055 -1;40146 -1;44191 -1;44416 -1;44434 -1;44649 -1;37400 -1;41593 -1;41600 -1;45374 -1;42155 -1;42962 -1;46211 -1;46277 -1;42163 -1;46216 -1;42967 -1;46292 -1;46640 -1;46740 -1;46753 -1;46836 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13698 B15936.0;25929 B15936.1;29279 B15936.2;29304 B15936.3;33990 B15936.4;33249 B15936.5;36042 B15936.6;39079 B15936.7;40116 B15936.8;33257 B15936.9;39051 B15936.10;36055 B15936.11;40146 B15936.12;44191 B15936.13;44416 B15936.14;44434 B15936.15;44649 B15936.16;37400 B15936.17;41593 B15936.18;41600 B15936.74;45374 B15936.20;42155 B15936.21;42962 B15936.22;46211 B15936.23;46277 B15936.24;42163 B15936.25;46216 B15936.26;42967 B15936.27;46292 B15936.28;46640 B15936.29;46740 B15936.30;46753 B15936.31;46836 B15936.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13694 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-149105) 8388608, degreeTerms% "13694 1;13697 -1;26888 -1;29512 -1;31496 -1;34124 -1;33249 -1;36042 -1;39079 -1;40116 -1;38738 -1;39544 -1;39562 -1;40676 -1;44191 -1;44416 -1;44434 -1;44649 -1;39488 -1;41648 -1;45307 -1;45489 -1;42155 -1;42962 -1;46211 -1;46277 -1;46382 -1;46416 -1;46422 -1;46590 -1;46640 -1;46740 -1;46753 -1;46836 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13697 B15936.0;26888 B15936.34;29512 B15936.35;31496 B15936.67;34124 B15936.37;33249 B15936.5;36042 B15936.6;39079 B15936.7;40116 B15936.8;38738 B15936.38;39544 B15936.39;39562 B15936.40;40676 B15936.41;44191 B15936.13;44416 B15936.14;44434 B15936.15;44649 B15936.16;39488 B15936.42;41648 B15936.43;45307 B15936.44;45489 B15936.45;42155 B15936.21;42962 B15936.22;46211 B15936.23;46277 B15936.24;46382 B15936.46;46416 B15936.47;46422 B15936.69;46590 B15936.49;46640 B15936.29;46740 B15936.30;46753 B15936.31;46836 B15936.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13694 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-916189) 67108864, degreeTerms% "13694 1;13696 -1;26896 -1;31489 -1;29530 -1;34152 -1;33257 -1;39051 -1;36055 -1;40146 -1;38738 -1;39544 -1;39562 -1;40676 -1;44191 -1;44416 -1;44434 -1;44649 -1;39484 -1;45324 -1;41658 -1;45509 -1;42163 -1;46216 -1;42967 -1;46292 -1;46382 -1;46416 -1;46422 -1;46590 -1;46640 -1;46740 -1;46753 -1;46836 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13696 B15936.0;26896 B15936.72;31489 B15936.60;29530 B15936.68;34152 B15936.61;33257 B15936.9;39051 B15936.10;36055 B15936.11;40146 B15936.12;38738 B15936.38;39544 B15936.39;39562 B15936.40;40676 B15936.41;44191 B15936.13;44416 B15936.14;44434 B15936.15;44649 B15936.16;39484 B15936.54;45324 B15936.55;41658 B15936.56;45509 B15936.57;42163 B15936.25;46216 B15936.26;42967 B15936.27;46292 B15936.28;46382 B15936.46;46416 B15936.47;46422 B15936.69;46590 B15936.49;46640 B15936.29;46740 B15936.30;46753 B15936.31;46836 B15936.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13694 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-236647) 16777216, degreeTerms% "13694 1;13695 -1;36784 -1;38548 -1;38540 -1;44938 -1;37400 -1;41593 -1;41600 -1;45374 -1;39488 -1;41648 -1;45307 -1;45489 -1;42155 -1;42962 -1;46211 -1;46277 -1;39484 -1;45324 -1;41658 -1;45509 -1;42163 -1;46216 -1;42967 -1;46292 -1;46382 -1;46416 -1;46422 -1;46590 -1;46640 -1;46740 -1;46753 -1;46836 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13695 B15936.0;36784 B15936.75;38548 B15936.51;38540 B15936.52;44938 B15936.73;37400 B15936.17;41593 B15936.18;41600 B15936.74;45374 B15936.20;39488 B15936.42;41648 B15936.43;45307 B15936.44;45489 B15936.45;42155 B15936.21;42962 B15936.22;46211 B15936.23;46277 B15936.24;39484 B15936.54;45324 B15936.55;41658 B15936.56;45509 B15936.57;42163 B15936.25;46216 B15936.26;42967 B15936.27;46292 B15936.28;46382 B15936.46;46416 B15936.47;46422 B15936.69;46590 B15936.49;46640 B15936.29;46740 B15936.30;46753 B15936.31;46836 B15936.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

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

end EN.Certificate.ReplayDegreeRows.Rows15936
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15952

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13701 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-724333) 67108864, degreeTerms% "13701 1;13707 -1;23028 -1;23995 -1;29275 -1;33991 -1;29508 -1;34125 -1;36037 -1;40117 -1;31490 -1;34173 -1;39053 -1;40161 -1;39546 -1;40678 -1;44417 -1;44651 -1;38550 -1;44950 -1;41589 -1;45377 -1;41642 -1;45492 -1;42957 -1;46278 -1;45337 -1;45539 -1;46237 -1;46312 -1;46417 -1;46591 -1;46741 -1;46837 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13707 B15936.0;23028 B15936.58;23995 B15936.59;29275 B15936.2;33991 B15936.4;29508 B15936.35;34125 B15936.37;36037 B15936.6;40117 B15936.8;31490 B15936.60;34173 B15936.61;39053 B15936.10;40161 B15936.12;39546 B15936.39;40678 B15936.41;44417 B15936.14;44651 B15936.16;38550 B15936.51;44950 B15936.53;41589 B15936.18;45377 B15936.20;41642 B15936.43;45492 B15936.45;42957 B15936.22;46278 B15936.24;45337 B15936.55;45539 B15936.57;46237 B15936.26;46312 B15936.28;46417 B15936.47;46591 B15936.49;46741 B15936.30;46837 B15936.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13701 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-359093) 33554432, degreeTerms% "13701 1;13706 -1;23059 -1;23995 -1;29321 -1;33991 -1;31503 -1;34125 -1;39090 -1;40117 -1;29565 -1;34173 -1;36077 -1;40161 -1;39582 -1;40678 -1;44445 -1;44651 -1;38601 -1;44950 -1;41608 -1;45377 -1;45300 -1;45492 -1;46203 -1;46278 -1;41719 -1;45539 -1;42999 -1;46312 -1;46441 -1;46591 -1;46763 -1;46837 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13706 B15936.0;23059 B15936.66;23995 B15936.59;29321 B15936.3;33991 B15936.4;31503 B15936.36;34125 B15936.37;39090 B15936.7;40117 B15936.8;29565 B15936.68;34173 B15936.61;36077 B15936.11;40161 B15936.12;39582 B15936.40;40678 B15936.41;44445 B15936.15;44651 B15936.16;38601 B15936.52;44950 B15936.53;41608 B15936.19;45377 B15936.20;45300 B15936.44;45492 B15936.45;46203 B15936.23;46278 B15936.24;41719 B15936.56;45539 B15936.57;42999 B15936.27;46312 B15936.28;46441 B15936.69;46591 B15936.49;46763 B15936.31;46837 B15936.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13701 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-733025) 67108864, degreeTerms% "13701 1;13705 -1;25922 -1;29275 -1;29321 -1;33991 -1;33228 -1;36037 -1;39090 -1;40117 -1;33251 -1;39053 -1;36077 -1;40161 -1;44192 -1;44417 -1;44445 -1;44651 -1;37395 -1;41589 -1;41608 -1;45377 -1;42133 -1;42957 -1;46203 -1;46278 -1;42159 -1;46237 -1;42999 -1;46312 -1;46641 -1;46741 -1;46763 -1;46837 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13705 B15936.0;25922 B15936.1;29275 B15936.2;29321 B15936.3;33991 B15936.4;33228 B15936.5;36037 B15936.6;39090 B15936.7;40117 B15936.8;33251 B15936.9;39053 B15936.10;36077 B15936.11;40161 B15936.12;44192 B15936.13;44417 B15936.14;44445 B15936.15;44651 B15936.16;37395 B15936.17;41589 B15936.18;41608 B15936.19;45377 B15936.20;42133 B15936.21;42957 B15936.22;46203 B15936.23;46278 B15936.24;42159 B15936.25;46237 B15936.26;42999 B15936.27;46312 B15936.28;46641 B15936.29;46741 B15936.30;46763 B15936.31;46837 B15936.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13701 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-716355) 67108864, degreeTerms% "13701 1;13704 -1;26854 -1;29508 -1;31503 -1;34125 -1;33228 -1;36037 -1;39090 -1;40117 -1;38739 -1;39546 -1;39582 -1;40678 -1;44192 -1;44417 -1;44445 -1;44651 -1;39443 -1;41642 -1;45300 -1;45492 -1;42133 -1;42957 -1;46203 -1;46278 -1;46386 -1;46417 -1;46441 -1;46591 -1;46641 -1;46741 -1;46763 -1;46837 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13704 B15936.0;26854 B15936.34;29508 B15936.35;31503 B15936.36;34125 B15936.37;33228 B15936.5;36037 B15936.6;39090 B15936.7;40117 B15936.8;38739 B15936.38;39546 B15936.39;39582 B15936.40;40678 B15936.41;44192 B15936.13;44417 B15936.14;44445 B15936.15;44651 B15936.16;39443 B15936.42;41642 B15936.43;45300 B15936.44;45492 B15936.45;42133 B15936.21;42957 B15936.22;46203 B15936.23;46278 B15936.24;46386 B15936.46;46417 B15936.47;46441 B15936.69;46591 B15936.49;46641 B15936.29;46741 B15936.30;46763 B15936.31;46837 B15936.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13701 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-100547) 8388608, degreeTerms% "13701 1;13703 -1;26901 -1;31490 -1;29565 -1;34173 -1;33251 -1;39053 -1;36077 -1;40161 -1;38739 -1;39546 -1;39582 -1;40678 -1;44192 -1;44417 -1;44445 -1;44651 -1;39512 -1;45337 -1;41719 -1;45539 -1;42159 -1;46237 -1;42999 -1;46312 -1;46386 -1;46417 -1;46441 -1;46591 -1;46641 -1;46741 -1;46763 -1;46837 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13703 B15936.0;26901 B15936.72;31490 B15936.60;29565 B15936.68;34173 B15936.61;33251 B15936.9;39053 B15936.10;36077 B15936.11;40161 B15936.12;38739 B15936.38;39546 B15936.39;39582 B15936.40;40678 B15936.41;44192 B15936.13;44417 B15936.14;44445 B15936.15;44651 B15936.16;39512 B15936.54;45337 B15936.55;41719 B15936.56;45539 B15936.57;42159 B15936.25;46237 B15936.26;42999 B15936.27;46312 B15936.28;46386 B15936.46;46417 B15936.47;46441 B15936.69;46591 B15936.49;46641 B15936.29;46741 B15936.30;46763 B15936.31;46837 B15936.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13701 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-211425) 16777216, degreeTerms% "13701 1;13702 -1;36797 -1;38550 -1;38601 -1;44950 -1;37395 -1;41589 -1;41608 -1;45377 -1;39443 -1;41642 -1;45300 -1;45492 -1;42133 -1;42957 -1;46203 -1;46278 -1;39512 -1;45337 -1;41719 -1;45539 -1;42159 -1;46237 -1;42999 -1;46312 -1;46386 -1;46417 -1;46441 -1;46591 -1;46641 -1;46741 -1;46763 -1;46837 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13702 B15936.0;36797 B15936.50;38550 B15936.51;38601 B15936.52;44950 B15936.53;37395 B15936.17;41589 B15936.18;41608 B15936.19;45377 B15936.20;39443 B15936.42;41642 B15936.43;45300 B15936.44;45492 B15936.45;42133 B15936.21;42957 B15936.22;46203 B15936.23;46278 B15936.24;39512 B15936.54;45337 B15936.55;41719 B15936.56;45539 B15936.57;42159 B15936.25;46237 B15936.26;42999 B15936.27;46312 B15936.28;46386 B15936.46;46417 B15936.47;46441 B15936.69;46591 B15936.49;46641 B15936.29;46741 B15936.30;46763 B15936.31;46837 B15936.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13708 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-404339) 33554432, degreeTerms% "13708 1;13714 -1;23029 -1;23996 -1;29276 -1;33992 -1;29513 -1;34128 -1;36039 -1;40119 -1;31487 -1;34170 -1;39052 -1;40159 -1;39548 -1;40680 -1;44418 -1;44652 -1;38552 -1;44951 -1;41591 -1;45378 -1;41647 -1;45494 -1;42959 -1;46279 -1;45304 -1;45537 -1;46226 -1;46311 -1;46419 -1;46593 -1;46742 -1;46838 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13714 B15936.0;23029 B15936.58;23996 B15936.59;29276 B15936.2;33992 B15936.4;29513 B15936.35;34128 B15936.37;36039 B15936.6;40119 B15936.8;31487 B15936.76;34170 B15936.61;39052 B15936.10;40159 B15936.12;39548 B15936.39;40680 B15936.41;44418 B15936.14;44652 B15936.16;38552 B15936.51;44951 B15936.53;41591 B15936.18;45378 B15936.20;41647 B15936.43;45494 B15936.45;42959 B15936.22;46279 B15936.24;45304 B15936.77;45537 B15936.57;46226 B15936.26;46311 B15936.28;46419 B15936.47;46593 B15936.49;46742 B15936.30;46838 B15936.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13708 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-453985) 33554432, degreeTerms% "13708 1;13713 -1;23058 -1;23996 -1;29320 -1;33992 -1;31506 -1;34128 -1;39091 -1;40119 -1;29551 -1;34170 -1;36071 -1;40159 -1;39580 -1;40680 -1;44444 -1;44652 -1;38596 -1;44951 -1;41596 -1;45378 -1;45305 -1;45494 -1;46206 -1;46279 -1;41696 -1;45537 -1;42992 -1;46311 -1;46440 -1;46593 -1;46762 -1;46838 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13713 B15936.0;23058 B15936.66;23996 B15936.59;29320 B15936.3;33992 B15936.4;31506 B15936.36;34128 B15936.37;39091 B15936.7;40119 B15936.8;29551 B15936.68;34170 B15936.61;36071 B15936.11;40159 B15936.12;39580 B15936.40;40680 B15936.41;44444 B15936.15;44652 B15936.16;38596 B15936.52;44951 B15936.53;41596 B15936.19;45378 B15936.20;45305 B15936.44;45494 B15936.45;46206 B15936.23;46279 B15936.24;41696 B15936.56;45537 B15936.57;42992 B15936.27;46311 B15936.28;46440 B15936.69;46593 B15936.49;46762 B15936.31;46838 B15936.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13708 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-707459) 33554432, degreeTerms% "13708 1;13712 -1;25923 -1;29276 -1;29320 -1;33992 -1;33241 -1;36039 -1;39091 -1;40119 -1;33229 -1;39052 -1;36071 -1;40159 -1;44193 -1;44418 -1;44444 -1;44652 -1;37397 -1;41591 -1;41596 -1;45378 -1;42148 -1;42959 -1;46206 -1;46279 -1;42134 -1;46226 -1;42992 -1;46311 -1;46642 -1;46742 -1;46762 -1;46838 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13712 B15936.0;25923 B15936.1;29276 B15936.2;29320 B15936.3;33992 B15936.4;33241 B15936.5;36039 B15936.6;39091 B15936.7;40119 B15936.8;33229 B15936.9;39052 B15936.10;36071 B15936.11;40159 B15936.12;44193 B15936.13;44418 B15936.14;44444 B15936.15;44652 B15936.16;37397 B15936.17;41591 B15936.18;41596 B15936.19;45378 B15936.20;42148 B15936.21;42959 B15936.22;46206 B15936.23;46279 B15936.24;42134 B15936.25;46226 B15936.26;42992 B15936.27;46311 B15936.28;46642 B15936.29;46742 B15936.30;46762 B15936.31;46838 B15936.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13708 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-252991) 33554432, degreeTerms% "13708 1;13711 -1;26889 -1;29513 -1;31506 -1;34128 -1;33241 -1;36039 -1;39091 -1;40119 -1;38741 -1;39548 -1;39580 -1;40680 -1;44193 -1;44418 -1;44444 -1;44652 -1;39503 -1;41647 -1;45305 -1;45494 -1;42148 -1;42959 -1;46206 -1;46279 -1;46387 -1;46419 -1;46440 -1;46593 -1;46642 -1;46742 -1;46762 -1;46838 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13711 B15936.0;26889 B15936.34;29513 B15936.35;31506 B15936.36;34128 B15936.37;33241 B15936.5;36039 B15936.6;39091 B15936.7;40119 B15936.8;38741 B15936.38;39548 B15936.39;39580 B15936.40;40680 B15936.41;44193 B15936.13;44418 B15936.14;44444 B15936.15;44652 B15936.16;39503 B15936.42;41647 B15936.43;45305 B15936.44;45494 B15936.45;42148 B15936.21;42959 B15936.22;46206 B15936.23;46279 B15936.24;46387 B15936.46;46419 B15936.47;46440 B15936.69;46593 B15936.49;46642 B15936.29;46742 B15936.30;46762 B15936.31;46838 B15936.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13708 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-465571) 67108864, degreeTerms% "13708 1;13710 -1;26857 -1;31487 -1;29551 -1;34170 -1;33229 -1;39052 -1;36071 -1;40159 -1;38741 -1;39548 -1;39580 -1;40680 -1;44193 -1;44418 -1;44444 -1;44652 -1;39446 -1;45304 -1;41696 -1;45537 -1;42134 -1;46226 -1;42992 -1;46311 -1;46387 -1;46419 -1;46440 -1;46593 -1;46642 -1;46742 -1;46762 -1;46838 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13710 B15936.0;26857 B15936.72;31487 B15936.76;29551 B15936.68;34170 B15936.61;33229 B15936.9;39052 B15936.10;36071 B15936.11;40159 B15936.12;38741 B15936.38;39548 B15936.39;39580 B15936.40;40680 B15936.41;44193 B15936.13;44418 B15936.14;44444 B15936.15;44652 B15936.16;39446 B15936.54;45304 B15936.77;41696 B15936.56;45537 B15936.57;42134 B15936.25;46226 B15936.26;42992 B15936.27;46311 B15936.28;46387 B15936.46;46419 B15936.47;46440 B15936.69;46593 B15936.49;46642 B15936.29;46742 B15936.30;46762 B15936.31;46838 B15936.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13708 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1240065) 67108864, degreeTerms% "13708 1;13709 -1;36799 -1;38552 -1;38596 -1;44951 -1;37397 -1;41591 -1;41596 -1;45378 -1;39503 -1;41647 -1;45305 -1;45494 -1;42148 -1;42959 -1;46206 -1;46279 -1;39446 -1;45304 -1;41696 -1;45537 -1;42134 -1;46226 -1;42992 -1;46311 -1;46387 -1;46419 -1;46440 -1;46593 -1;46642 -1;46742 -1;46762 -1;46838 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13709 B15936.0;36799 B15936.50;38552 B15936.51;38596 B15936.52;44951 B15936.53;37397 B15936.17;41591 B15936.18;41596 B15936.19;45378 B15936.20;39503 B15936.42;41647 B15936.43;45305 B15936.44;45494 B15936.45;42148 B15936.21;42959 B15936.22;46206 B15936.23;46279 B15936.24;39446 B15936.54;45304 B15936.77;41696 B15936.56;45537 B15936.57;42134 B15936.25;46226 B15936.26;42992 B15936.27;46311 B15936.28;46387 B15936.46;46419 B15936.47;46440 B15936.69;46593 B15936.49;46642 B15936.29;46742 B15936.30;46762 B15936.31;46838 B15936.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13715 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (483187) 33554432, degreeTerms% "13715 1;13721 -1;23030 -1;23997 -1;29280 -1;33994 -1;29509 -1;34126 -1;36041 -1;40121 -1;31488 -1;34171 -1;39055 -1;40163 -1;39545 -1;40677 -1;44419 -1;44655 -1;38554 -1;44952 -1;41594 -1;45379 -1;41645 -1;45493 -1;42961 -1;46280 -1;45331 -1;45538 -1;46239 -1;46313 -1;46418 -1;46592 -1;46743 -1;46839 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13721 B15936.0;23030 B15936.58;23997 B15936.59;29280 B15936.2;33994 B15936.4;29509 B15936.35;34126 B15936.37;36041 B15936.6;40121 B15936.8;31488 B15936.76;34171 B15936.61;39055 B15936.10;40163 B15936.12;39545 B15936.39;40677 B15936.41;44419 B15936.14;44655 B15936.16;38554 B15936.51;44952 B15936.53;41594 B15936.63;45379 B15936.20;41645 B15936.43;45493 B15936.45;42961 B15936.22;46280 B15936.24;45331 B15936.77;45538 B15936.57;46239 B15936.26;46313 B15936.28;46418 B15936.47;46592 B15936.49;46743 B15936.30;46839 B15936.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13715 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1266685) 67108864, degreeTerms% "13715 1;13720 -1;23060 -1;23997 -1;29325 -1;33994 -1;31504 -1;34126 -1;39093 -1;40121 -1;29556 -1;34171 -1;36079 -1;40163 -1;39579 -1;40677 -1;44446 -1;44655 -1;38603 -1;44952 -1;41616 -1;45379 -1;45303 -1;45493 -1;46209 -1;46280 -1;41714 -1;45538 -1;43002 -1;46313 -1;46439 -1;46592 -1;46764 -1;46839 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13720 B15936.0;23060 B15936.66;23997 B15936.59;29325 B15936.3;33994 B15936.4;31504 B15936.36;34126 B15936.37;39093 B15936.7;40121 B15936.8;29556 B15936.68;34171 B15936.61;36079 B15936.11;40163 B15936.12;39579 B15936.40;40677 B15936.41;44446 B15936.15;44655 B15936.16;38603 B15936.52;44952 B15936.53;41616 B15936.19;45379 B15936.20;45303 B15936.44;45493 B15936.45;46209 B15936.23;46280 B15936.24;41714 B15936.56;45538 B15936.57;43002 B15936.27;46313 B15936.28;46439 B15936.69;46592 B15936.49;46764 B15936.31;46839 B15936.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13715 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (618341) 67108864, degreeTerms% "13715 1;13719 -1;25930 -1;29280 -1;29325 -1;33994 -1;33244 -1;36041 -1;39093 -1;40121 -1;33254 -1;39055 -1;36079 -1;40163 -1;44195 -1;44419 -1;44446 -1;44655 -1;37405 -1;41594 -1;41616 -1;45379 -1;42151 -1;42961 -1;46209 -1;46280 -1;42162 -1;46239 -1;43002 -1;46313 -1;46643 -1;46743 -1;46764 -1;46839 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13719 B15936.0;25930 B15936.1;29280 B15936.2;29325 B15936.3;33994 B15936.4;33244 B15936.5;36041 B15936.6;39093 B15936.7;40121 B15936.8;33254 B15936.9;39055 B15936.10;36079 B15936.11;40163 B15936.12;44195 B15936.13;44419 B15936.14;44446 B15936.15;44655 B15936.16;37405 B15936.17;41594 B15936.63;41616 B15936.19;45379 B15936.20;42151 B15936.21;42961 B15936.22;46209 B15936.23;46280 B15936.24;42162 B15936.25;46239 B15936.26;43002 B15936.27;46313 B15936.28;46643 B15936.29;46743 B15936.30;46764 B15936.31;46839 B15936.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13715 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (14679) 4194304, degreeTerms% "13715 1;13718 -1;26863 -1;29509 -1;31504 -1;34126 -1;33244 -1;36041 -1;39093 -1;40121 -1;38727 -1;39545 -1;39579 -1;40677 -1;44195 -1;44419 -1;44446 -1;44655 -1;39464 -1;41645 -1;45303 -1;45493 -1;42151 -1;42961 -1;46209 -1;46280 -1;46371 -1;46418 -1;46439 -1;46592 -1;46643 -1;46743 -1;46764 -1;46839 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13718 B15936.0;26863 B15936.34;29509 B15936.35;31504 B15936.36;34126 B15936.37;33244 B15936.5;36041 B15936.6;39093 B15936.7;40121 B15936.8;38727 B15936.78;39545 B15936.39;39579 B15936.40;40677 B15936.41;44195 B15936.13;44419 B15936.14;44446 B15936.15;44655 B15936.16;39464 B15936.42;41645 B15936.43;45303 B15936.44;45493 B15936.45;42151 B15936.21;42961 B15936.22;46209 B15936.23;46280 B15936.24;46371 B15936.79;46418 B15936.47;46439 B15936.69;46592 B15936.49;46643 B15936.29;46743 B15936.30;46764 B15936.31;46839 B15936.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15952
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15968

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13715 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (414231) 67108864, degreeTerms% "13715 1;13717 -1;26866 -1;31488 -1;29556 -1;34171 -1;33254 -1;39055 -1;36079 -1;40163 -1;38727 -1;39545 -1;39579 -1;40677 -1;44195 -1;44419 -1;44446 -1;44655 -1;39467 -1;45331 -1;41714 -1;45538 -1;42162 -1;46239 -1;43002 -1;46313 -1;46371 -1;46418 -1;46439 -1;46592 -1;46643 -1;46743 -1;46764 -1;46839 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13717 B15936.0;26866 B15936.72;31488 B15936.76;29556 B15936.68;34171 B15936.61;33254 B15936.9;39055 B15936.10;36079 B15936.11;40163 B15936.12;38727 B15936.78;39545 B15936.39;39579 B15936.40;40677 B15936.41;44195 B15936.13;44419 B15936.14;44446 B15936.15;44655 B15936.16;39467 B15936.54;45331 B15936.77;41714 B15936.56;45538 B15936.57;42162 B15936.25;46239 B15936.26;43002 B15936.27;46313 B15936.28;46371 B15936.79;46418 B15936.47;46439 B15936.69;46592 B15936.49;46643 B15936.29;46743 B15936.30;46764 B15936.31;46839 B15936.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13715 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (970661) 67108864, degreeTerms% "13715 1;13716 -1;36803 -1;38554 -1;38603 -1;44952 -1;37405 -1;41594 -1;41616 -1;45379 -1;39464 -1;41645 -1;45303 -1;45493 -1;42151 -1;42961 -1;46209 -1;46280 -1;39467 -1;45331 -1;41714 -1;45538 -1;42162 -1;46239 -1;43002 -1;46313 -1;46371 -1;46418 -1;46439 -1;46592 -1;46643 -1;46743 -1;46764 -1;46839 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13716 B15936.0;36803 B15936.50;38554 B15936.51;38603 B15936.52;44952 B15936.53;37405 B15936.17;41594 B15936.63;41616 B15936.19;45379 B15936.20;39464 B15936.42;41645 B15936.43;45303 B15936.44;45493 B15936.45;42151 B15936.21;42961 B15936.22;46209 B15936.23;46280 B15936.24;39467 B15936.54;45331 B15936.77;41714 B15936.56;45538 B15936.57;42162 B15936.25;46239 B15936.26;43002 B15936.27;46313 B15936.28;46371 B15936.79;46418 B15936.47;46439 B15936.69;46592 B15936.49;46643 B15936.29;46743 B15936.30;46764 B15936.31;46839 B15936.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13722 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-708525) 33554432, degreeTerms% "13722 1;13728 -1;23031 -1;23998 -1;29292 -1;33995 -1;29514 -1;34129 -1;36060 -1;40134 -1;31473 -1;34159 -1;39057 -1;40164 -1;39527 -1;40662 -1;44421 -1;44656 -1;38565 -1;44953 -1;41625 -1;45380 -1;41683 -1;45495 -1;42984 -1;46281 -1;45309 -1;45525 -1;46240 -1;46314 -1;46408 -1;46583 -1;46744 -1;46840 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13728 B15936.0;23031 B15936.58;23998 B15936.59;29292 B15936.2;33995 B15936.4;29514 B15936.35;34129 B15936.37;36060 B15936.6;40134 B15936.8;31473 B15936.76;34159 B15936.61;39057 B15936.10;40164 B15936.12;39527 B15936.39;40662 B15936.41;44421 B15936.14;44656 B15936.16;38565 B15936.51;44953 B15936.53;41625 B15936.63;45380 B15936.20;41683 B15936.43;45495 B15936.45;42984 B15936.22;46281 B15936.24;45309 B15936.77;45525 B15936.57;46240 B15936.64;46314 B15936.28;46408 B15936.80;46583 B15936.81;46744 B15936.30;46840 B15936.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13722 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-68505) 4194304, degreeTerms% "13722 1;13727 -1;23061 -1;23998 -1;29341 -1;33995 -1;31507 -1;34129 -1;39095 -1;40134 -1;29541 -1;34159 -1;36087 -1;40164 -1;39569 -1;40662 -1;44448 -1;44656 -1;38607 -1;44953 -1;41631 -1;45380 -1;45329 -1;45495 -1;46213 -1;46281 -1;41700 -1;45525 -1;43009 -1;46314 -1;46426 -1;46583 -1;46765 -1;46840 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13727 B15936.0;23061 B15936.66;23998 B15936.59;29341 B15936.3;33995 B15936.4;31507 B15936.36;34129 B15936.37;39095 B15936.7;40134 B15936.8;29541 B15936.68;34159 B15936.61;36087 B15936.11;40164 B15936.12;39569 B15936.40;40662 B15936.41;44448 B15936.15;44656 B15936.16;38607 B15936.52;44953 B15936.53;41631 B15936.74;45380 B15936.20;45329 B15936.44;45495 B15936.45;46213 B15936.82;46281 B15936.24;41700 B15936.56;45525 B15936.57;43009 B15936.27;46314 B15936.28;46426 B15936.69;46583 B15936.81;46765 B15936.31;46840 B15936.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13722 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-48159) 4194304, degreeTerms% "13722 1;13726 -1;25949 -1;29292 -1;29341 -1;33995 -1;33302 -1;36060 -1;39095 -1;40134 -1;33277 -1;39057 -1;36087 -1;40164 -1;44198 -1;44421 -1;44448 -1;44656 -1;37436 -1;41625 -1;41631 -1;45380 -1;42217 -1;42984 -1;46213 -1;46281 -1;42187 -1;46240 -1;43009 -1;46314 -1;46644 -1;46744 -1;46765 -1;46840 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13726 B15936.0;25949 B15936.1;29292 B15936.2;29341 B15936.3;33995 B15936.4;33302 B15936.5;36060 B15936.6;39095 B15936.7;40134 B15936.8;33277 B15936.9;39057 B15936.10;36087 B15936.11;40164 B15936.12;44198 B15936.13;44421 B15936.14;44448 B15936.15;44656 B15936.16;37436 B15936.17;41625 B15936.63;41631 B15936.74;45380 B15936.20;42217 B15936.21;42984 B15936.22;46213 B15936.82;46281 B15936.24;42187 B15936.25;46240 B15936.64;43009 B15936.27;46314 B15936.28;46644 B15936.29;46744 B15936.30;46765 B15936.31;46840 B15936.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13722 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1014187) 67108864, degreeTerms% "13722 1;13725 -1;26890 -1;29514 -1;31507 -1;34129 -1;33302 -1;36060 -1;39095 -1;40134 -1;38729 -1;39527 -1;39569 -1;40662 -1;44198 -1;44421 -1;44448 -1;44656 -1;39508 -1;41683 -1;45329 -1;45495 -1;42217 -1;42984 -1;46213 -1;46281 -1;46372 -1;46408 -1;46426 -1;46583 -1;46644 -1;46744 -1;46765 -1;46840 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13725 B15936.0;26890 B15936.34;29514 B15936.35;31507 B15936.36;34129 B15936.37;33302 B15936.5;36060 B15936.6;39095 B15936.7;40134 B15936.8;38729 B15936.38;39527 B15936.39;39569 B15936.40;40662 B15936.41;44198 B15936.13;44421 B15936.14;44448 B15936.15;44656 B15936.16;39508 B15936.42;41683 B15936.43;45329 B15936.44;45495 B15936.45;42217 B15936.21;42984 B15936.22;46213 B15936.82;46281 B15936.24;46372 B15936.46;46408 B15936.80;46426 B15936.69;46583 B15936.81;46644 B15936.29;46744 B15936.30;46765 B15936.31;46840 B15936.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13722 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-854235) 67108864, degreeTerms% "13722 1;13724 -1;26839 -1;31473 -1;29541 -1;34159 -1;33277 -1;39057 -1;36087 -1;40164 -1;38729 -1;39527 -1;39569 -1;40662 -1;44198 -1;44421 -1;44448 -1;44656 -1;39448 -1;45309 -1;41700 -1;45525 -1;42187 -1;46240 -1;43009 -1;46314 -1;46372 -1;46408 -1;46426 -1;46583 -1;46644 -1;46744 -1;46765 -1;46840 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13724 B15936.0;26839 B15936.72;31473 B15936.76;29541 B15936.68;34159 B15936.61;33277 B15936.9;39057 B15936.10;36087 B15936.11;40164 B15936.12;38729 B15936.38;39527 B15936.39;39569 B15936.40;40662 B15936.41;44198 B15936.13;44421 B15936.14;44448 B15936.15;44656 B15936.16;39448 B15936.54;45309 B15936.77;41700 B15936.56;45525 B15936.57;42187 B15936.25;46240 B15936.64;43009 B15936.27;46314 B15936.28;46372 B15936.46;46408 B15936.80;46426 B15936.69;46583 B15936.81;46644 B15936.29;46744 B15936.30;46765 B15936.31;46840 B15936.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13722 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-996541) 67108864, degreeTerms% "13722 1;13723 -1;36813 -1;38565 -1;38607 -1;44953 -1;37436 -1;41625 -1;41631 -1;45380 -1;39508 -1;41683 -1;45329 -1;45495 -1;42217 -1;42984 -1;46213 -1;46281 -1;39448 -1;45309 -1;41700 -1;45525 -1;42187 -1;46240 -1;43009 -1;46314 -1;46372 -1;46408 -1;46426 -1;46583 -1;46644 -1;46744 -1;46765 -1;46840 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13723 B15936.0;36813 B15936.50;38565 B15936.51;38607 B15936.52;44953 B15936.53;37436 B15936.17;41625 B15936.63;41631 B15936.74;45380 B15936.20;39508 B15936.42;41683 B15936.43;45329 B15936.44;45495 B15936.45;42217 B15936.21;42984 B15936.22;46213 B15936.82;46281 B15936.24;39448 B15936.54;45309 B15936.77;41700 B15936.56;45525 B15936.57;42187 B15936.25;46240 B15936.64;43009 B15936.27;46314 B15936.28;46372 B15936.46;46408 B15936.80;46426 B15936.69;46583 B15936.81;46644 B15936.29;46744 B15936.30;46765 B15936.31;46840 B15936.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13729 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-719393) 67108864, degreeTerms% "13729 1;13735 -1;23032 -1;23999 -1;29293 -1;33997 -1;29515 -1;34131 -1;36053 -1;40135 -1;31476 -1;34162 -1;39059 -1;40166 -1;39530 -1;40664 -1;44423 -1;44657 -1;38535 -1;44935 -1;41598 -1;45381 -1;41653 -1;45496 -1;42965 -1;46282 -1;45317 -1;45527 -1;46241 -1;46315 -1;46410 -1;46585 -1;46745 -1;46841 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13735 B15936.0;23032 B15936.58;23999 B15936.59;29293 B15936.2;33997 B15936.4;29515 B15936.35;34131 B15936.37;36053 B15936.6;40135 B15936.8;31476 B15936.76;34162 B15936.61;39059 B15936.10;40166 B15936.12;39530 B15936.39;40664 B15936.41;44423 B15936.14;44657 B15936.16;38535 B15936.51;44935 B15936.53;41598 B15936.63;45381 B15936.20;41653 B15936.43;45496 B15936.45;42965 B15936.22;46282 B15936.24;45317 B15936.77;45527 B15936.57;46241 B15936.64;46315 B15936.28;46410 B15936.80;46585 B15936.81;46745 B15936.30;46841 B15936.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13729 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-265549) 67108864, degreeTerms% "13729 1;13734 -1;23062 -1;23999 -1;29342 -1;33997 -1;31508 -1;34131 -1;39096 -1;40135 -1;29546 -1;34162 -1;36089 -1;40166 -1;39571 -1;40664 -1;44449 -1;44657 -1;38587 -1;44935 -1;41633 -1;45381 -1;45321 -1;45496 -1;46214 -1;46282 -1;41705 -1;45527 -1;43012 -1;46315 -1;46428 -1;46585 -1;46766 -1;46841 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13734 B15936.0;23062 B15936.66;23999 B15936.59;29342 B15936.3;33997 B15936.4;31508 B15936.36;34131 B15936.37;39096 B15936.7;40135 B15936.8;29546 B15936.68;34162 B15936.61;36089 B15936.11;40166 B15936.12;39571 B15936.40;40664 B15936.41;44449 B15936.15;44657 B15936.16;38587 B15936.52;44935 B15936.53;41633 B15936.74;45381 B15936.20;45321 B15936.44;45496 B15936.45;46214 B15936.82;46282 B15936.24;41705 B15936.56;45527 B15936.57;43012 B15936.27;46315 B15936.28;46428 B15936.69;46585 B15936.81;46766 B15936.31;46841 B15936.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13729 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-121737) 67108864, degreeTerms% "13729 1;13733 -1;25950 -1;29293 -1;29342 -1;33997 -1;33300 -1;36053 -1;39096 -1;40135 -1;33283 -1;39059 -1;36089 -1;40166 -1;44199 -1;44423 -1;44449 -1;44657 -1;37426 -1;41598 -1;41633 -1;45381 -1;42210 -1;42965 -1;46214 -1;46282 -1;42193 -1;46241 -1;43012 -1;46315 -1;46645 -1;46745 -1;46766 -1;46841 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13733 B15936.0;25950 B15936.1;29293 B15936.2;29342 B15936.3;33997 B15936.4;33300 B15936.5;36053 B15936.6;39096 B15936.7;40135 B15936.8;33283 B15936.9;39059 B15936.10;36089 B15936.11;40166 B15936.12;44199 B15936.13;44423 B15936.14;44449 B15936.15;44657 B15936.16;37426 B15936.17;41598 B15936.63;41633 B15936.74;45381 B15936.20;42210 B15936.21;42965 B15936.22;46214 B15936.82;46282 B15936.24;42193 B15936.25;46241 B15936.64;43012 B15936.27;46315 B15936.28;46645 B15936.29;46745 B15936.30;46766 B15936.31;46841 B15936.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13729 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1048843) 67108864, degreeTerms% "13729 1;13732 -1;26891 -1;29515 -1;31508 -1;34131 -1;33300 -1;36053 -1;39096 -1;40135 -1;38731 -1;39530 -1;39571 -1;40664 -1;44199 -1;44423 -1;44449 -1;44657 -1;39483 -1;41653 -1;45321 -1;45496 -1;42210 -1;42965 -1;46214 -1;46282 -1;46374 -1;46410 -1;46428 -1;46585 -1;46645 -1;46745 -1;46766 -1;46841 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13732 B15936.0;26891 B15936.34;29515 B15936.35;31508 B15936.36;34131 B15936.37;33300 B15936.5;36053 B15936.6;39096 B15936.7;40135 B15936.8;38731 B15936.38;39530 B15936.39;39571 B15936.40;40664 B15936.41;44199 B15936.13;44423 B15936.14;44449 B15936.15;44657 B15936.16;39483 B15936.42;41653 B15936.43;45321 B15936.44;45496 B15936.45;42210 B15936.21;42965 B15936.22;46214 B15936.82;46282 B15936.24;46374 B15936.46;46410 B15936.80;46428 B15936.69;46585 B15936.81;46645 B15936.29;46745 B15936.30;46766 B15936.31;46841 B15936.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13729 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-93665) 33554432, degreeTerms% "13729 1;13731 -1;26848 -1;31476 -1;29546 -1;34162 -1;33283 -1;39059 -1;36089 -1;40166 -1;38731 -1;39530 -1;39571 -1;40664 -1;44199 -1;44423 -1;44449 -1;44657 -1;39452 -1;45317 -1;41705 -1;45527 -1;42193 -1;46241 -1;43012 -1;46315 -1;46374 -1;46410 -1;46428 -1;46585 -1;46645 -1;46745 -1;46766 -1;46841 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13731 B15936.0;26848 B15936.72;31476 B15936.76;29546 B15936.68;34162 B15936.61;33283 B15936.9;39059 B15936.10;36089 B15936.11;40166 B15936.12;38731 B15936.38;39530 B15936.39;39571 B15936.40;40664 B15936.41;44199 B15936.13;44423 B15936.14;44449 B15936.15;44657 B15936.16;39452 B15936.54;45317 B15936.77;41705 B15936.56;45527 B15936.57;42193 B15936.25;46241 B15936.64;43012 B15936.27;46315 B15936.28;46374 B15936.46;46410 B15936.80;46428 B15936.69;46585 B15936.81;46645 B15936.29;46745 B15936.30;46766 B15936.31;46841 B15936.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13729 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-174487) 16777216, degreeTerms% "13729 1;13730 -1;36787 -1;38535 -1;38587 -1;44935 -1;37426 -1;41598 -1;41633 -1;45381 -1;39483 -1;41653 -1;45321 -1;45496 -1;42210 -1;42965 -1;46214 -1;46282 -1;39452 -1;45317 -1;41705 -1;45527 -1;42193 -1;46241 -1;43012 -1;46315 -1;46374 -1;46410 -1;46428 -1;46585 -1;46645 -1;46745 -1;46766 -1;46841 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13730 B15936.0;36787 B15936.50;38535 B15936.51;38587 B15936.52;44935 B15936.53;37426 B15936.17;41598 B15936.63;41633 B15936.74;45381 B15936.20;39483 B15936.42;41653 B15936.43;45321 B15936.44;45496 B15936.45;42210 B15936.21;42965 B15936.22;46214 B15936.82;46282 B15936.24;39452 B15936.54;45317 B15936.77;41705 B15936.56;45527 B15936.57;42193 B15936.25;46241 B15936.64;43012 B15936.27;46315 B15936.28;46374 B15936.46;46410 B15936.80;46428 B15936.69;46585 B15936.81;46645 B15936.29;46745 B15936.30;46766 B15936.31;46841 B15936.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13736 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-245559) 33554432, degreeTerms% "13736 1;13740 -1;23035 -1;24000 -1;29299 -1;33998 -1;29517 -1;34132 -2;36066 -1;40137 -2;31482 -1;39061 -1;39531 -1;40665 -1;44425 -1;44658 -1;38572 -1;44954 -1;41627 -1;45382 -1;41685 -1;45498 -2;42988 -1;46285 -2;45314 -1;46217 -1;46411 -1;46586 -1;46747 -1;46842 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13740 B15936.33;23035 B15936.58;24000 B15936.59;29299 B15936.2;33998 B15936.4;29517 B15936.35;34132 B15936.37;36066 B15936.6;40137 B15936.8;31482 B15936.76;34132 B15936.61;39061 B15936.10;40137 B15936.12;39531 B15936.39;40665 B15936.41;44425 B15936.14;44658 B15936.16;38572 B15936.51;44954 B15936.53;41627 B15936.63;45382 B15936.20;41685 B15936.43;45498 B15936.45;42988 B15936.22;46285 B15936.24;45314 B15936.77;45498 B15936.57;46217 B15936.64;46285 B15936.28;46411 B15936.80;46586 B15936.81;46747 B15936.30;46842 B15936.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13736 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-245559) 33554432, degreeTerms% "13736 1;13740 -1;23035 -1;24000 -1;29299 -1;33998 -1;31482 -1;34132 -2;39061 -1;40137 -2;29517 -1;36066 -1;39531 -1;40665 -1;44425 -1;44658 -1;38572 -1;44954 -1;41627 -1;45382 -1;45314 -1;45498 -2;46217 -1;46285 -2;41685 -1;42988 -1;46411 -1;46586 -1;46747 -1;46842 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13740 B15936.33;23035 B15936.58;24000 B15936.59;29299 B15936.2;33998 B15936.4;29517 B15936.35;34132 B15936.37;36066 B15936.6;40137 B15936.8;31482 B15936.76;34132 B15936.61;39061 B15936.10;40137 B15936.12;39531 B15936.39;40665 B15936.41;44425 B15936.14;44658 B15936.16;38572 B15936.51;44954 B15936.53;41627 B15936.63;45382 B15936.20;41685 B15936.43;45498 B15936.45;42988 B15936.22;46285 B15936.24;45314 B15936.77;45498 B15936.57;46217 B15936.64;46285 B15936.28;46411 B15936.80;46586 B15936.81;46747 B15936.30;46842 B15936.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15968
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15984

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13736 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-277607) 8388608, degreeTerms% "13736 1;13739 -1;25951 -1;29299 -2;33998 -1;33282 -2;36066 -2;39061 -2;40137 -2;44200 -1;44425 -2;44658 -1;37437 -1;41627 -2;45382 -1;42192 -2;42988 -2;46217 -2;46285 -2;46646 -1;46747 -2;46842 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13739 B15936.0;25951 B15936.1;29299 B15936.2;29299 B15936.3;33998 B15936.4;33282 B15936.5;36066 B15936.6;39061 B15936.7;40137 B15936.8;33282 B15936.9;39061 B15936.10;36066 B15936.11;40137 B15936.12;44200 B15936.13;44425 B15936.14;44425 B15936.15;44658 B15936.16;37437 B15936.17;41627 B15936.63;41627 B15936.74;45382 B15936.20;42192 B15936.21;42988 B15936.22;46217 B15936.82;46285 B15936.24;42192 B15936.25;46217 B15936.64;42988 B15936.27;46285 B15936.28;46646 B15936.29;46747 B15936.30;46747 B15936.31;46842 B15936.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13736 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-541359) 67108864, degreeTerms% "13736 1;13738 -1;26845 -1;29517 -1;31482 -1;34132 -1;33282 -1;36066 -1;39061 -1;40137 -1;38732 -1;39531 -2;40665 -1;44200 -1;44425 -2;44658 -1;39456 -1;41685 -1;45314 -1;45498 -1;42192 -1;42988 -1;46217 -1;46285 -1;46375 -1;46411 -2;46586 -1;46646 -1;46747 -2;46842 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13738 B15936.33;26845 B15936.34;29517 B15936.35;31482 B15936.67;34132 B15936.37;33282 B15936.5;36066 B15936.6;39061 B15936.7;40137 B15936.8;38732 B15936.38;39531 B15936.39;39531 B15936.40;40665 B15936.41;44200 B15936.13;44425 B15936.14;44425 B15936.15;44658 B15936.16;39456 B15936.42;41685 B15936.43;45314 B15936.83;45498 B15936.45;42192 B15936.21;42988 B15936.22;46217 B15936.82;46285 B15936.24;46375 B15936.46;46411 B15936.80;46411 B15936.69;46586 B15936.81;46646 B15936.29;46747 B15936.30;46747 B15936.31;46842 B15936.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13736 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-541359) 67108864, degreeTerms% "13736 1;13738 -1;26845 -1;31482 -1;29517 -1;34132 -1;33282 -1;39061 -1;36066 -1;40137 -1;38732 -1;39531 -2;40665 -1;44200 -1;44425 -2;44658 -1;39456 -1;45314 -1;41685 -1;45498 -1;42192 -1;46217 -1;42988 -1;46285 -1;46375 -1;46411 -2;46586 -1;46646 -1;46747 -2;46842 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13738 B15936.33;26845 B15936.34;29517 B15936.35;31482 B15936.67;34132 B15936.37;33282 B15936.5;36066 B15936.6;39061 B15936.7;40137 B15936.8;38732 B15936.38;39531 B15936.39;39531 B15936.40;40665 B15936.41;44200 B15936.13;44425 B15936.14;44425 B15936.15;44658 B15936.16;39456 B15936.42;41685 B15936.43;45314 B15936.83;45498 B15936.45;42192 B15936.21;42988 B15936.22;46217 B15936.82;46285 B15936.24;46375 B15936.46;46411 B15936.80;46411 B15936.69;46586 B15936.81;46646 B15936.29;46747 B15936.30;46747 B15936.31;46842 B15936.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13736 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-342759) 33554432, degreeTerms% "13736 1;13737 -1;36814 -1;38572 -2;44954 -1;37437 -1;41627 -2;45382 -1;39456 -2;41685 -2;45314 -2;45498 -2;42192 -2;42988 -2;46217 -2;46285 -2;46375 -1;46411 -2;46586 -1;46646 -1;46747 -2;46842 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13737 B15936.0;36814 B15936.50;38572 B15936.51;38572 B15936.52;44954 B15936.53;37437 B15936.17;41627 B15936.63;41627 B15936.74;45382 B15936.20;39456 B15936.42;41685 B15936.43;45314 B15936.83;45498 B15936.45;42192 B15936.21;42988 B15936.22;46217 B15936.82;46285 B15936.24;39456 B15936.54;45314 B15936.77;41685 B15936.56;45498 B15936.57;42192 B15936.25;46217 B15936.64;42988 B15936.27;46285 B15936.28;46375 B15936.46;46411 B15936.80;46411 B15936.69;46586 B15936.81;46646 B15936.29;46747 B15936.30;46747 B15936.31;46842 B15936.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13741 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1462555) 67108864, degreeTerms% "13741 1;13747 -1;23036 -1;24001 -1;29300 -1;34000 -1;29522 -1;34135 -1;36069 -1;40139 -1;31483 -1;34151 -1;39062 -1;40147 -1;39533 -1;40667 -1;44426 -1;44659 -1;38567 -1;44939 -1;41629 -1;45383 -1;41690 -1;45500 -1;42990 -1;46286 -1;45313 -1;45508 -1;46219 -1;46293 -1;46413 -1;46588 -1;46748 -1;46843 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13747 B15936.0;23036 B15936.58;24001 B15936.59;29300 B15936.2;34000 B15936.4;29522 B15936.35;34135 B15936.37;36069 B15936.6;40139 B15936.8;31483 B15936.76;34151 B15936.61;39062 B15936.10;40147 B15936.12;39533 B15936.39;40667 B15936.41;44426 B15936.14;44659 B15936.16;38567 B15936.51;44939 B15936.73;41629 B15936.63;45383 B15936.20;41690 B15936.43;45500 B15936.45;42990 B15936.22;46286 B15936.24;45313 B15936.77;45508 B15936.57;46219 B15936.26;46293 B15936.28;46413 B15936.80;46588 B15936.81;46748 B15936.30;46843 B15936.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13741 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-157193) 8388608, degreeTerms% "13741 1;13746 -1;23043 -1;24001 -1;29308 -1;34000 -1;31497 -1;34135 -1;39080 -1;40139 -1;29526 -1;34151 -1;36057 -1;40147 -1;39561 -1;40667 -1;44435 -1;44659 -1;38542 -1;44939 -1;41603 -1;45383 -1;45334 -1;45500 -1;46218 -1;46286 -1;41655 -1;45508 -1;42969 -1;46293 -1;46421 -1;46588 -1;46754 -1;46843 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13746 B15936.0;23043 B15936.66;24001 B15936.59;29308 B15936.3;34000 B15936.4;31497 B15936.67;34135 B15936.37;39080 B15936.7;40139 B15936.8;29526 B15936.68;34151 B15936.61;36057 B15936.11;40147 B15936.12;39561 B15936.40;40667 B15936.41;44435 B15936.15;44659 B15936.16;38542 B15936.52;44939 B15936.73;41603 B15936.74;45383 B15936.20;45334 B15936.44;45500 B15936.45;46218 B15936.82;46286 B15936.24;41655 B15936.56;45508 B15936.57;42969 B15936.27;46293 B15936.28;46421 B15936.69;46588 B15936.81;46754 B15936.31;46843 B15936.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13741 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1439387) 67108864, degreeTerms% "13741 1;13745 -1;25952 -1;29300 -1;29308 -1;34000 -1;33303 -1;36069 -1;39080 -1;40139 -1;33281 -1;39062 -1;36057 -1;40147 -1;44201 -1;44426 -1;44435 -1;44659 -1;37427 -1;41629 -1;41603 -1;45383 -1;42218 -1;42990 -1;46218 -1;46286 -1;42190 -1;46219 -1;42969 -1;46293 -1;46647 -1;46748 -1;46754 -1;46843 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13745 B15936.0;25952 B15936.1;29300 B15936.2;29308 B15936.3;34000 B15936.4;33303 B15936.5;36069 B15936.6;39080 B15936.7;40139 B15936.8;33281 B15936.9;39062 B15936.10;36057 B15936.11;40147 B15936.12;44201 B15936.13;44426 B15936.14;44435 B15936.15;44659 B15936.16;37427 B15936.84;41629 B15936.63;41603 B15936.74;45383 B15936.20;42218 B15936.21;42990 B15936.22;46218 B15936.82;46286 B15936.24;42190 B15936.25;46219 B15936.26;42969 B15936.27;46293 B15936.28;46647 B15936.29;46748 B15936.30;46754 B15936.31;46843 B15936.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13741 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1283781) 67108864, degreeTerms% "13741 1;13744 -1;26893 -1;29522 -1;31497 -1;34135 -1;33303 -1;36069 -1;39080 -1;40139 -1;38734 -1;39533 -1;39561 -1;40667 -1;44201 -1;44426 -1;44435 -1;44659 -1;39490 -1;41690 -1;45334 -1;45500 -1;42218 -1;42990 -1;46218 -1;46286 -1;46377 -1;46413 -1;46421 -1;46588 -1;46647 -1;46748 -1;46754 -1;46843 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13744 B15936.0;26893 B15936.34;29522 B15936.35;31497 B15936.67;34135 B15936.37;33303 B15936.5;36069 B15936.6;39080 B15936.7;40139 B15936.8;38734 B15936.38;39533 B15936.39;39561 B15936.40;40667 B15936.41;44201 B15936.13;44426 B15936.14;44435 B15936.15;44659 B15936.16;39490 B15936.42;41690 B15936.43;45334 B15936.44;45500 B15936.45;42218 B15936.21;42990 B15936.22;46218 B15936.82;46286 B15936.24;46377 B15936.46;46413 B15936.80;46421 B15936.69;46588 B15936.81;46647 B15936.29;46748 B15936.30;46754 B15936.31;46843 B15936.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13741 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1142143) 67108864, degreeTerms% "13741 1;13743 -1;26846 -1;31483 -1;29526 -1;34151 -1;33281 -1;39062 -1;36057 -1;40147 -1;38734 -1;39533 -1;39561 -1;40667 -1;44201 -1;44426 -1;44435 -1;44659 -1;39451 -1;45313 -1;41655 -1;45508 -1;42190 -1;46219 -1;42969 -1;46293 -1;46377 -1;46413 -1;46421 -1;46588 -1;46647 -1;46748 -1;46754 -1;46843 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13743 B15936.0;26846 B15936.72;31483 B15936.76;29526 B15936.68;34151 B15936.61;33281 B15936.9;39062 B15936.10;36057 B15936.11;40147 B15936.12;38734 B15936.38;39533 B15936.39;39561 B15936.40;40667 B15936.41;44201 B15936.13;44426 B15936.14;44435 B15936.15;44659 B15936.16;39451 B15936.54;45313 B15936.77;41655 B15936.56;45508 B15936.57;42190 B15936.25;46219 B15936.26;42969 B15936.27;46293 B15936.28;46377 B15936.46;46413 B15936.80;46421 B15936.69;46588 B15936.81;46647 B15936.29;46748 B15936.30;46754 B15936.31;46843 B15936.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13741 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-720625) 67108864, degreeTerms% "13741 1;13742 -1;36788 -1;38567 -1;38542 -1;44939 -1;37427 -1;41629 -1;41603 -1;45383 -1;39490 -1;41690 -1;45334 -1;45500 -1;42218 -1;42990 -1;46218 -1;46286 -1;39451 -1;45313 -1;41655 -1;45508 -1;42190 -1;46219 -1;42969 -1;46293 -1;46377 -1;46413 -1;46421 -1;46588 -1;46647 -1;46748 -1;46754 -1;46843 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13742 B15936.0;36788 B15936.75;38567 B15936.51;38542 B15936.52;44939 B15936.73;37427 B15936.84;41629 B15936.63;41603 B15936.74;45383 B15936.20;39490 B15936.42;41690 B15936.43;45334 B15936.44;45500 B15936.45;42218 B15936.21;42990 B15936.22;46218 B15936.82;46286 B15936.24;39451 B15936.54;45313 B15936.77;41655 B15936.56;45508 B15936.57;42190 B15936.25;46219 B15936.26;42969 B15936.27;46293 B15936.28;46377 B15936.46;46413 B15936.80;46421 B15936.69;46588 B15936.81;46647 B15936.29;46748 B15936.30;46754 B15936.31;46843 B15936.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13748 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-117701) 8388608, degreeTerms% "13748 1;13754 -1;23037 -1;24002 -1;29296 -1;34001 -1;29518 -1;34136 -1;36062 -1;40140 -1;31484 -1;34166 -1;39064 -1;40169 -1;39535 -1;40669 -1;44427 -1;44661 -1;38569 -1;44956 -1;41601 -1;45386 -1;41684 -1;45503 -1;42985 -1;46287 -1;45316 -1;45532 -1;46245 -1;46319 -1;46418 -1;46592 -1;46749 -1;46844 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13754 B15936.0;23037 B15936.58;24002 B15936.59;29296 B15936.2;34001 B15936.4;29518 B15936.35;34136 B15936.37;36062 B15936.6;40140 B15936.8;31484 B15936.76;34166 B15936.61;39064 B15936.10;40169 B15936.12;39535 B15936.39;40669 B15936.41;44427 B15936.14;44661 B15936.16;38569 B15936.51;44956 B15936.53;41601 B15936.18;45386 B15936.20;41684 B15936.43;45503 B15936.45;42985 B15936.22;46287 B15936.24;45316 B15936.77;45532 B15936.57;46245 B15936.64;46319 B15936.28;46418 B15936.80;46592 B15936.81;46749 B15936.30;46844 B15936.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13748 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-884195) 33554432, degreeTerms% "13748 1;13753 -1;23064 -1;24002 -1;29334 -1;34001 -1;31504 -1;34136 -1;39097 -1;40140 -1;29547 -1;34166 -1;36083 -1;40169 -1;39575 -1;40669 -1;44451 -1;44661 -1;38605 -1;44956 -1;41623 -1;45386 -1;45303 -1;45503 -1;46222 -1;46287 -1;41704 -1;45532 -1;43006 -1;46319 -1;46434 -1;46592 -1;46768 -1;46844 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13753 B15936.0;23064 B15936.66;24002 B15936.59;29334 B15936.3;34001 B15936.4;31504 B15936.67;34136 B15936.37;39097 B15936.7;40140 B15936.8;29547 B15936.68;34166 B15936.61;36083 B15936.11;40169 B15936.12;39575 B15936.40;40669 B15936.41;44451 B15936.15;44661 B15936.16;38605 B15936.52;44956 B15936.53;41623 B15936.19;45386 B15936.20;45303 B15936.83;45503 B15936.45;46222 B15936.82;46287 B15936.24;41704 B15936.56;45532 B15936.57;43006 B15936.27;46319 B15936.28;46434 B15936.69;46592 B15936.81;46768 B15936.31;46844 B15936.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13748 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-495081) 33554432, degreeTerms% "13748 1;13752 -1;25935 -1;29296 -1;29334 -1;34001 -1;33237 -1;36062 -1;39097 -1;40140 -1;33262 -1;39064 -1;36083 -1;40169 -1;44202 -1;44427 -1;44451 -1;44661 -1;37413 -1;41601 -1;41623 -1;45386 -1;42142 -1;42985 -1;46222 -1;46287 -1;42179 -1;46245 -1;43006 -1;46319 -1;46648 -1;46749 -1;46768 -1;46844 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13752 B15936.0;25935 B15936.1;29296 B15936.2;29334 B15936.3;34001 B15936.4;33237 B15936.5;36062 B15936.6;39097 B15936.7;40140 B15936.8;33262 B15936.9;39064 B15936.10;36083 B15936.11;40169 B15936.12;44202 B15936.13;44427 B15936.14;44451 B15936.15;44661 B15936.16;37413 B15936.17;41601 B15936.18;41623 B15936.19;45386 B15936.20;42142 B15936.21;42985 B15936.22;46222 B15936.82;46287 B15936.24;42179 B15936.25;46245 B15936.64;43006 B15936.27;46319 B15936.28;46648 B15936.29;46749 B15936.30;46768 B15936.31;46844 B15936.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13748 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-906855) 67108864, degreeTerms% "13748 1;13751 -1;26855 -1;29518 -1;31504 -1;34136 -1;33237 -1;36062 -1;39097 -1;40140 -1;38733 -1;39535 -1;39575 -1;40669 -1;44202 -1;44427 -1;44451 -1;44661 -1;39445 -1;41684 -1;45303 -1;45503 -1;42142 -1;42985 -1;46222 -1;46287 -1;46376 -1;46418 -1;46434 -1;46592 -1;46648 -1;46749 -1;46768 -1;46844 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13751 B15936.0;26855 B15936.34;29518 B15936.35;31504 B15936.67;34136 B15936.37;33237 B15936.5;36062 B15936.6;39097 B15936.7;40140 B15936.8;38733 B15936.85;39535 B15936.39;39575 B15936.40;40669 B15936.41;44202 B15936.13;44427 B15936.14;44451 B15936.15;44661 B15936.16;39445 B15936.42;41684 B15936.43;45303 B15936.83;45503 B15936.45;42142 B15936.21;42985 B15936.22;46222 B15936.82;46287 B15936.24;46376 B15936.86;46418 B15936.80;46434 B15936.69;46592 B15936.81;46648 B15936.29;46749 B15936.30;46768 B15936.31;46844 B15936.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13748 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-543537) 33554432, degreeTerms% "13748 1;13750 -1;26849 -1;31484 -1;29547 -1;34166 -1;33262 -1;39064 -1;36083 -1;40169 -1;38733 -1;39535 -1;39575 -1;40669 -1;44202 -1;44427 -1;44451 -1;44661 -1;39458 -1;45316 -1;41704 -1;45532 -1;42179 -1;46245 -1;43006 -1;46319 -1;46376 -1;46418 -1;46434 -1;46592 -1;46648 -1;46749 -1;46768 -1;46844 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13750 B15936.0;26849 B15936.72;31484 B15936.76;29547 B15936.68;34166 B15936.61;33262 B15936.9;39064 B15936.10;36083 B15936.11;40169 B15936.12;38733 B15936.85;39535 B15936.39;39575 B15936.40;40669 B15936.41;44202 B15936.13;44427 B15936.14;44451 B15936.15;44661 B15936.16;39458 B15936.54;45316 B15936.77;41704 B15936.56;45532 B15936.57;42179 B15936.25;46245 B15936.64;43006 B15936.27;46319 B15936.28;46376 B15936.86;46418 B15936.80;46434 B15936.69;46592 B15936.81;46648 B15936.29;46749 B15936.30;46768 B15936.31;46844 B15936.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13748 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-239641) 8388608, degreeTerms% "13748 1;13749 -1;36807 -1;38569 -1;38605 -1;44956 -1;37413 -1;41601 -1;41623 -1;45386 -1;39445 -1;41684 -1;45303 -1;45503 -1;42142 -1;42985 -1;46222 -1;46287 -1;39458 -1;45316 -1;41704 -1;45532 -1;42179 -1;46245 -1;43006 -1;46319 -1;46376 -1;46418 -1;46434 -1;46592 -1;46648 -1;46749 -1;46768 -1;46844 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13749 B15936.0;36807 B15936.50;38569 B15936.51;38605 B15936.52;44956 B15936.53;37413 B15936.17;41601 B15936.18;41623 B15936.19;45386 B15936.20;39445 B15936.42;41684 B15936.43;45303 B15936.83;45503 B15936.45;42142 B15936.21;42985 B15936.22;46222 B15936.82;46287 B15936.24;39458 B15936.54;45316 B15936.77;41704 B15936.56;45532 B15936.57;42179 B15936.25;46245 B15936.64;43006 B15936.27;46319 B15936.28;46376 B15936.86;46418 B15936.80;46434 B15936.69;46592 B15936.81;46648 B15936.29;46749 B15936.30;46768 B15936.31;46844 B15936.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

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

end EN.Certificate.ReplayDegreeRows.Rows15984
end
