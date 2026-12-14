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
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows17664
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P028
public import ENReplay.Keys.P051
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P065
public import ENReplay.Keys.P069
public import ENReplay.Keys.P070
public import ENReplay.Keys.P072
public import ENReplay.Keys.P074
public import ENReplay.Keys.P076
public import ENReplay.Keys.P077

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows17664

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15434 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-5477) 2097152, degreeTerms% "15434 1;15437 -1;31172 -1;34462 -1;34468 -1;36694 -1;39997 -2;42576 -2;42586 -2;43390 -2;45772 -1;46887 -1;46892 -1;47165 -1;44327 -1;45885 -1;45901 -1;47249 -1;45939 -2;47376 -2;47398 -2;47609 -2;47266 -1;47645 -1;47651 -1;47761 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15437 B17664.0;31172 B17664.1;34462 B17664.2;34468 B17664.3;36694 B17664.4;39997 B17664.5;42576 B17664.6;42586 B17664.7;43390 B17664.8;39997 B17664.9;42576 B17664.10;42586 B17664.11;43390 B17664.12;45772 B17664.13;46887 B17664.14;46892 B17664.15;47165 B17664.16;44327 B17664.17;45885 B17664.18;45901 B17664.19;47249 B17664.20;45939 B17664.21;47376 B17664.22;47398 B17664.23;47609 B17664.24;45939 B17664.25;47376 B17664.26;47398 B17664.27;47609 B17664.28;47266 B17664.29;47645 B17664.30;47651 B17664.31;47761 B17664.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15434 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-147489) 67108864, degreeTerms% "15434 1;15436 -1;30706 -1;37655 -1;37662 -1;42392 -1;39997 -1;42576 -1;42586 -1;43390 -1;34456 -1;42440 -1;42446 -1;46859 -1;45772 -1;46887 -1;46892 -1;47165 -1;34504 -1;42625 -1;42633 -1;46933 -1;45939 -1;47376 -1;47398 -1;47609 -1;36719 -1;43426 -1;43430 -1;47188 -1;47266 -1;47645 -1;47651 -1;47761 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15436 B17664.33;30706 B17664.34;37655 B17664.35;37662 B17664.36;42392 B17664.37;39997 B17664.5;42576 B17664.6;42586 B17664.7;43390 B17664.8;34456 B17664.38;42440 B17664.39;42446 B17664.40;46859 B17664.41;45772 B17664.13;46887 B17664.14;46892 B17664.15;47165 B17664.16;34504 B17664.42;42625 B17664.43;42633 B17664.44;46933 B17664.45;45939 B17664.21;47376 B17664.22;47398 B17664.23;47609 B17664.24;36719 B17664.46;43426 B17664.47;43430 B17664.48;47188 B17664.49;47266 B17664.29;47645 B17664.30;47651 B17664.31;47761 B17664.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-147489) 67108864, degreeTerms% "15434 1;15436 -1;30706 -1;37655 -1;37662 -1;42392 -1;39997 -1;42576 -1;42586 -1;43390 -1;34456 -1;42440 -1;42446 -1;46859 -1;45772 -1;46887 -1;46892 -1;47165 -1;34504 -1;42625 -1;42633 -1;46933 -1;45939 -1;47376 -1;47398 -1;47609 -1;36719 -1;43426 -1;43430 -1;47188 -1;47266 -1;47645 -1;47651 -1;47761 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15434 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-25423) 67108864, degreeTerms% "15434 1;15435 -1;31158 -1;39948 -1;39957 -1;45729 -1;44327 -1;45885 -1;45901 -1;47249 -1;34504 -2;42625 -2;42633 -2;46933 -2;45939 -2;47376 -2;47398 -2;47609 -2;36719 -1;43426 -1;43430 -1;47188 -1;47266 -1;47645 -1;47651 -1;47761 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15435 B17664.0;31158 B17664.50;39948 B17664.51;39957 B17664.52;45729 B17664.53;44327 B17664.17;45885 B17664.18;45901 B17664.19;47249 B17664.20;34504 B17664.42;42625 B17664.43;42633 B17664.44;46933 B17664.45;45939 B17664.21;47376 B17664.22;47398 B17664.23;47609 B17664.24;34504 B17664.54;42625 B17664.55;42633 B17664.56;46933 B17664.57;45939 B17664.25;47376 B17664.26;47398 B17664.27;47609 B17664.28;36719 B17664.46;43426 B17664.47;43430 B17664.48;47188 B17664.49;47266 B17664.29;47645 B17664.30;47651 B17664.31;47761 B17664.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15440 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-357403) 33554432, degreeTerms% "15440 1;15445 -1;30665 -1;34426 -1;34464 -1;36695 -1;37658 -1;42394 -1;42578 -1;43391 -1;37663 -1;42397 -1;42579 -1;43392 -1;42428 -1;46860 -1;46888 -1;47166 -1;39990 -1;45734 -1;45899 -1;47250 -1;42606 -1;46924 -1;47381 -1;47610 -1;42658 -1;46954 -1;47396 -1;47611 -1;43422 -1;47184 -1;47638 -1;47762 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15445 B17664.58;30665 B17664.59;34426 B17664.60;34464 B17664.2;36695 B17664.4;37658 B17664.35;42394 B17664.37;42578 B17664.6;43391 B17664.8;37663 B17664.61;42397 B17664.62;42579 B17664.10;43392 B17664.12;42428 B17664.39;46860 B17664.41;46888 B17664.14;47166 B17664.16;39990 B17664.51;45734 B17664.53;45899 B17664.18;47250 B17664.63;42606 B17664.43;46924 B17664.45;47381 B17664.64;47610 B17664.24;42658 B17664.55;46954 B17664.57;47396 B17664.26;47611 B17664.65;43422 B17664.47;47184 B17664.49;47638 B17664.30;47762 B17664.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-357403) 33554432, degreeTerms% "15440 1;15445 -1;30665 -1;34426 -1;34464 -1;36695 -1;37658 -1;42394 -1;42578 -1;43391 -1;37663 -1;42397 -1;42579 -1;43392 -1;42428 -1;46860 -1;46888 -1;47166 -1;39990 -1;45734 -1;45899 -1;47250 -1;42606 -1;46924 -1;47381 -1;47610 -1;42658 -1;46954 -1;47396 -1;47611 -1;43422 -1;47184 -1;47638 -1;47762 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15440 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-740257) 67108864, degreeTerms% "15440 1;15444 -1;31154 -1;34464 -2;36695 -1;39950 -1;42578 -2;43391 -1;39959 -1;42579 -2;43392 -1;45745 -1;46888 -2;47166 -1;44324 -1;45899 -2;47250 -1;45894 -1;47381 -2;47610 -1;45948 -1;47396 -2;47611 -1;47262 -1;47638 -2;47762 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15444 B17664.0;31154 B17664.1;34464 B17664.2;34464 B17664.3;36695 B17664.4;39950 B17664.5;42578 B17664.6;42578 B17664.7;43391 B17664.8;39959 B17664.9;42579 B17664.10;42579 B17664.11;43392 B17664.12;45745 B17664.13;46888 B17664.14;46888 B17664.15;47166 B17664.16;44324 B17664.66;45899 B17664.18;45899 B17664.19;47250 B17664.63;45894 B17664.21;47381 B17664.64;47381 B17664.67;47610 B17664.24;45948 B17664.25;47396 B17664.26;47396 B17664.27;47611 B17664.65;47262 B17664.68;47638 B17664.30;47638 B17664.69;47762 B17664.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15440 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-484083) 33554432, degreeTerms% "15440 1;15443 -1;30685 -1;37658 -2;42394 -1;39950 -1;42578 -2;43391 -1;34447 -1;42428 -2;46860 -1;45745 -1;46888 -2;47166 -1;34489 -1;42606 -2;46924 -1;45894 -1;47381 -2;47610 -1;36715 -1;43422 -2;47184 -1;47262 -1;47638 -2;47762 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15443 B17664.0;30685 B17664.34;37658 B17664.35;37658 B17664.36;42394 B17664.37;39950 B17664.5;42578 B17664.6;42578 B17664.7;43391 B17664.8;34447 B17664.38;42428 B17664.39;42428 B17664.40;46860 B17664.41;45745 B17664.13;46888 B17664.14;46888 B17664.15;47166 B17664.16;34489 B17664.42;42606 B17664.43;42606 B17664.44;46924 B17664.45;45894 B17664.21;47381 B17664.64;47381 B17664.67;47610 B17664.24;36715 B17664.46;43422 B17664.47;43422 B17664.48;47184 B17664.49;47262 B17664.68;47638 B17664.30;47638 B17664.69;47762 B17664.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15440 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-439953) 33554432, degreeTerms% "15440 1;15442 -1;30702 -1;37663 -2;42397 -1;39959 -1;42579 -2;43392 -1;34447 -1;42428 -2;46860 -1;45745 -1;46888 -2;47166 -1;34519 -1;42658 -2;46954 -1;45948 -1;47396 -2;47611 -1;36715 -1;43422 -2;47184 -1;47262 -1;47638 -2;47762 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15442 B17664.0;30702 B17664.70;37663 B17664.61;37663 B17664.71;42397 B17664.62;39959 B17664.9;42579 B17664.10;42579 B17664.11;43392 B17664.12;34447 B17664.38;42428 B17664.39;42428 B17664.40;46860 B17664.41;45745 B17664.13;46888 B17664.14;46888 B17664.15;47166 B17664.16;34519 B17664.54;42658 B17664.55;42658 B17664.56;46954 B17664.57;45948 B17664.25;47396 B17664.26;47396 B17664.27;47611 B17664.65;36715 B17664.46;43422 B17664.47;43422 B17664.48;47184 B17664.49;47262 B17664.68;47638 B17664.30;47638 B17664.69;47762 B17664.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15440 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-684015) 33554432, degreeTerms% "15440 1;15441 -1;31183 -1;39990 -2;45734 -1;44324 -1;45899 -2;47250 -1;34489 -1;42606 -2;46924 -1;45894 -1;47381 -2;47610 -1;34519 -1;42658 -2;46954 -1;45948 -1;47396 -2;47611 -1;36715 -1;43422 -2;47184 -1;47262 -1;47638 -2;47762 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15441 B17664.0;31183 B17664.50;39990 B17664.51;39990 B17664.52;45734 B17664.53;44324 B17664.66;45899 B17664.18;45899 B17664.19;47250 B17664.63;34489 B17664.42;42606 B17664.43;42606 B17664.44;46924 B17664.45;45894 B17664.21;47381 B17664.64;47381 B17664.67;47610 B17664.24;34519 B17664.54;42658 B17664.55;42658 B17664.56;46954 B17664.57;45948 B17664.25;47396 B17664.26;47396 B17664.27;47611 B17664.65;36715 B17664.46;43422 B17664.47;43422 B17664.48;47184 B17664.49;47262 B17664.68;47638 B17664.30;47638 B17664.69;47762 B17664.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15446 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-158361) 67108864, degreeTerms% "15446 1;15450 -1;30666 -1;34427 -1;34465 -1;36696 -1;37664 -2;42398 -2;42580 -2;43393 -2;42447 -1;46861 -1;46890 -1;47167 -1;39965 -1;45732 -1;45898 -1;47250 -1;42640 -2;46945 -2;47395 -2;47611 -2;43433 -1;47191 -1;47650 -1;47763 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15450 B17664.58;30666 B17664.59;34427 B17664.60;34465 B17664.2;36696 B17664.4;37664 B17664.35;42398 B17664.37;42580 B17664.6;43393 B17664.8;37664 B17664.61;42398 B17664.62;42580 B17664.10;43393 B17664.12;42447 B17664.39;46861 B17664.41;46890 B17664.14;47167 B17664.16;39965 B17664.51;45732 B17664.53;45898 B17664.18;47250 B17664.20;42640 B17664.43;46945 B17664.45;47395 B17664.22;47611 B17664.24;42640 B17664.55;46945 B17664.57;47395 B17664.26;47611 B17664.28;43433 B17664.47;47191 B17664.49;47650 B17664.30;47763 B17664.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-158361) 67108864, degreeTerms% "15446 1;15450 -1;30666 -1;34427 -1;34465 -1;36696 -1;37664 -2;42398 -2;42580 -2;43393 -2;42447 -1;46861 -1;46890 -1;47167 -1;39965 -1;45732 -1;45898 -1;47250 -1;42640 -2;46945 -2;47395 -2;47611 -2;43433 -1;47191 -1;47650 -1;47763 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15446 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-5647) 524288, degreeTerms% "15446 1;15449 -1;31161 -1;34465 -2;36696 -1;39967 -2;42580 -4;43393 -2;45766 -1;46890 -2;47167 -1;44317 -1;45898 -2;47250 -1;45931 -2;47395 -4;47611 -2;47267 -1;47650 -2;47763 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15449 B17664.0;31161 B17664.1;34465 B17664.2;34465 B17664.3;36696 B17664.4;39967 B17664.5;42580 B17664.6;42580 B17664.7;43393 B17664.8;39967 B17664.9;42580 B17664.10;42580 B17664.11;43393 B17664.12;45766 B17664.13;46890 B17664.14;46890 B17664.15;47167 B17664.16;44317 B17664.66;45898 B17664.18;45898 B17664.19;47250 B17664.20;45931 B17664.21;47395 B17664.22;47395 B17664.23;47611 B17664.24;45931 B17664.25;47395 B17664.26;47395 B17664.27;47611 B17664.28;47267 B17664.68;47650 B17664.30;47650 B17664.69;47763 B17664.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15446 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (119649) 67108864, degreeTerms% "15446 1;15448 -1;30708 -1;37664 -2;42398 -1;39967 -1;42580 -2;43393 -1;34458 -1;42447 -2;46861 -1;45766 -1;46890 -2;47167 -1;34509 -1;42640 -2;46945 -1;45931 -1;47395 -2;47611 -1;36722 -1;43433 -2;47191 -1;47267 -1;47650 -2;47763 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15448 B17664.72;30708 B17664.34;37664 B17664.35;37664 B17664.36;42398 B17664.37;39967 B17664.5;42580 B17664.6;42580 B17664.7;43393 B17664.8;34458 B17664.38;42447 B17664.39;42447 B17664.40;46861 B17664.41;45766 B17664.13;46890 B17664.14;46890 B17664.15;47167 B17664.16;34509 B17664.42;42640 B17664.43;42640 B17664.44;46945 B17664.45;45931 B17664.21;47395 B17664.22;47395 B17664.23;47611 B17664.24;36722 B17664.46;43433 B17664.47;43433 B17664.48;47191 B17664.49;47267 B17664.68;47650 B17664.30;47650 B17664.69;47763 B17664.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (119649) 67108864, degreeTerms% "15446 1;15448 -1;30708 -1;37664 -2;42398 -1;39967 -1;42580 -2;43393 -1;34458 -1;42447 -2;46861 -1;45766 -1;46890 -2;47167 -1;34509 -1;42640 -2;46945 -1;45931 -1;47395 -2;47611 -1;36722 -1;43433 -2;47191 -1;47267 -1;47650 -2;47763 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15446 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-44991) 67108864, degreeTerms% "15446 1;15447 -1;31164 -1;39965 -2;45732 -1;44317 -1;45898 -2;47250 -1;34509 -2;42640 -4;46945 -2;45931 -2;47395 -4;47611 -2;36722 -1;43433 -2;47191 -1;47267 -1;47650 -2;47763 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15447 B17664.0;31164 B17664.50;39965 B17664.51;39965 B17664.52;45732 B17664.53;44317 B17664.66;45898 B17664.18;45898 B17664.19;47250 B17664.20;34509 B17664.42;42640 B17664.43;42640 B17664.44;46945 B17664.45;45931 B17664.21;47395 B17664.22;47395 B17664.23;47611 B17664.24;34509 B17664.54;42640 B17664.55;42640 B17664.56;46945 B17664.57;45931 B17664.25;47395 B17664.26;47395 B17664.27;47611 B17664.28;36722 B17664.46;43433 B17664.47;43433 B17664.48;47191 B17664.49;47267 B17664.68;47650 B17664.30;47650 B17664.69;47763 B17664.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows17664
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17680

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15451 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-237601) 33554432, degreeTerms% "15451 1;15453 -1;30667 -1;34428 -1;34469 -1;36697 -1;37659 -2;42395 -3;42583 -4;43394 -3;46862 -1;46893 -3;47168 -2;39988 -1;45735 -1;45904 -1;47251 -1;47393 -2;47613 -3;47764 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15453 B17664.73;30667 B17664.59;34428 B17664.60;34469 B17664.2;36697 B17664.4;37659 B17664.35;42395 B17664.37;42583 B17664.6;43394 B17664.8;37659 B17664.61;42395 B17664.62;42583 B17664.10;43394 B17664.12;42395 B17664.39;46862 B17664.41;46893 B17664.14;47168 B17664.16;39988 B17664.51;45735 B17664.53;45904 B17664.18;47251 B17664.63;42583 B17664.43;46893 B17664.45;47393 B17664.22;47613 B17664.24;42583 B17664.55;46893 B17664.57;47393 B17664.26;47613 B17664.28;43394 B17664.47;47168 B17664.49;47613 B17664.30;47764 B17664.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-237601) 33554432, degreeTerms% "15451 1;15453 -1;30667 -1;34428 -1;34469 -1;36697 -1;37659 -2;42395 -3;42583 -4;43394 -3;46862 -1;46893 -3;47168 -2;39988 -1;45735 -1;45904 -1;47251 -1;47393 -2;47613 -3;47764 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15451 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-587573) 67108864, degreeTerms% "15451 1;15452 -1;31173 -1;34469 -2;36697 -1;39988 -2;42583 -4;43394 -2;45735 -1;46893 -2;47168 -1;44335 -1;45904 -4;47251 -2;47393 -4;47613 -4;47764 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15452 B17664.74;31173 B17664.1;34469 B17664.2;34469 B17664.3;36697 B17664.4;39988 B17664.5;42583 B17664.6;42583 B17664.7;43394 B17664.8;39988 B17664.9;42583 B17664.10;42583 B17664.11;43394 B17664.12;45735 B17664.13;46893 B17664.14;46893 B17664.15;47168 B17664.16;44335 B17664.66;45904 B17664.18;45904 B17664.19;47251 B17664.63;45904 B17664.21;47393 B17664.22;47393 B17664.23;47613 B17664.24;45904 B17664.25;47393 B17664.26;47393 B17664.27;47613 B17664.28;47251 B17664.29;47613 B17664.30;47613 B17664.69;47764 B17664.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15451 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-237601) 33554432, degreeTerms% "15451 1;15453 -1;30667 -1;37659 -2;42395 -3;39988 -1;42583 -4;43394 -3;34428 -1;46862 -1;45735 -1;46893 -3;47168 -2;34469 -1;45904 -1;47393 -2;47613 -3;36697 -1;47251 -1;47764 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15453 B17664.73;30667 B17664.59;34428 B17664.60;34469 B17664.2;36697 B17664.4;37659 B17664.35;42395 B17664.37;42583 B17664.6;43394 B17664.8;37659 B17664.61;42395 B17664.62;42583 B17664.10;43394 B17664.12;42395 B17664.39;46862 B17664.41;46893 B17664.14;47168 B17664.16;39988 B17664.51;45735 B17664.53;45904 B17664.18;47251 B17664.63;42583 B17664.43;46893 B17664.45;47393 B17664.22;47613 B17664.24;42583 B17664.55;46893 B17664.57;47393 B17664.26;47613 B17664.28;43394 B17664.47;47168 B17664.49;47613 B17664.30;47764 B17664.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-237601) 33554432, degreeTerms% "15451 1;15453 -1;30667 -1;37659 -2;42395 -3;39988 -1;42583 -4;43394 -3;34428 -1;46862 -1;45735 -1;46893 -3;47168 -2;34469 -1;45904 -1;47393 -2;47613 -3;36697 -1;47251 -1;47764 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15451 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-587573) 67108864, degreeTerms% "15451 1;15452 -1;31173 -1;39988 -2;45735 -1;44335 -1;45904 -4;47251 -2;34469 -2;42583 -4;46893 -2;47393 -4;47613 -4;36697 -1;43394 -2;47168 -1;47764 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15452 B17664.74;31173 B17664.1;34469 B17664.2;34469 B17664.3;36697 B17664.4;39988 B17664.5;42583 B17664.6;42583 B17664.7;43394 B17664.8;39988 B17664.9;42583 B17664.10;42583 B17664.11;43394 B17664.12;45735 B17664.13;46893 B17664.14;46893 B17664.15;47168 B17664.16;44335 B17664.66;45904 B17664.18;45904 B17664.19;47251 B17664.63;45904 B17664.21;47393 B17664.22;47393 B17664.23;47613 B17664.24;45904 B17664.25;47393 B17664.26;47393 B17664.27;47613 B17664.28;47251 B17664.29;47613 B17664.30;47613 B17664.69;47764 B17664.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15454 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-582145) 33554432, degreeTerms% "15454 1;15457 -1;30668 -1;34429 -1;34470 -1;36698 -1;37645 -1;42399 -2;42560 -2;43395 -2;37665 -1;42412 -1;42587 -1;43405 -1;46864 -1;46895 -2;47169 -2;39977 -1;45746 -1;45905 -1;47252 -1;47366 -1;47614 -2;42650 -1;46947 -1;47401 -1;47629 -1;47765 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15457 B17664.74;30668 B17664.59;34429 B17664.60;34470 B17664.2;36698 B17664.4;37645 B17664.35;42399 B17664.37;42560 B17664.6;43395 B17664.8;37665 B17664.61;42412 B17664.62;42587 B17664.10;43405 B17664.12;42399 B17664.39;46864 B17664.41;46895 B17664.14;47169 B17664.16;39977 B17664.51;45746 B17664.53;45905 B17664.18;47252 B17664.63;42560 B17664.43;46895 B17664.45;47366 B17664.22;47614 B17664.24;42650 B17664.55;46947 B17664.57;47401 B17664.26;47629 B17664.65;43395 B17664.47;47169 B17664.49;47614 B17664.30;47765 B17664.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15454 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1251179) 67108864, degreeTerms% "15454 1;15456 -1;30692 -1;34429 -1;34514 -1;36698 -1;37665 -1;42399 -1;42650 -1;43395 -1;37689 -1;42412 -2;42662 -2;43405 -2;46864 -1;46947 -2;47169 -2;39998 -1;45746 -1;45952 -1;47252 -1;42587 -1;46895 -1;47401 -1;47614 -1;47431 -1;47629 -2;47765 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15456 B17664.74;30692 B17664.75;34429 B17664.60;34514 B17664.3;36698 B17664.4;37665 B17664.76;42399 B17664.37;42650 B17664.7;43395 B17664.8;37689 B17664.71;42412 B17664.62;42662 B17664.11;43405 B17664.12;42412 B17664.40;46864 B17664.41;46947 B17664.15;47169 B17664.16;39998 B17664.52;45746 B17664.53;45952 B17664.19;47252 B17664.63;42587 B17664.44;46895 B17664.45;47401 B17664.67;47614 B17664.24;42662 B17664.56;46947 B17664.57;47431 B17664.27;47629 B17664.65;43405 B17664.48;47169 B17664.49;47629 B17664.31;47765 B17664.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15454 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-520149) 33554432, degreeTerms% "15454 1;15455 -1;31174 -1;34470 -1;34514 -1;36698 -1;39977 -1;42560 -1;42650 -1;43395 -1;39998 -1;42587 -1;42662 -1;43405 -1;45746 -1;46895 -1;46947 -1;47169 -1;44336 -1;45905 -2;45952 -2;47252 -2;47366 -1;47401 -2;47614 -2;47431 -1;47629 -2;47765 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15455 B17664.74;31174 B17664.1;34470 B17664.2;34514 B17664.3;36698 B17664.4;39977 B17664.5;42560 B17664.6;42650 B17664.7;43395 B17664.8;39998 B17664.9;42587 B17664.10;42662 B17664.11;43405 B17664.12;45746 B17664.13;46895 B17664.14;46947 B17664.15;47169 B17664.16;44336 B17664.66;45905 B17664.18;45952 B17664.19;47252 B17664.63;45905 B17664.21;47366 B17664.22;47401 B17664.67;47614 B17664.24;45952 B17664.25;47401 B17664.26;47431 B17664.27;47629 B17664.65;47252 B17664.29;47614 B17664.30;47629 B17664.31;47765 B17664.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15454 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-582145) 33554432, degreeTerms% "15454 1;15457 -1;30668 -1;37645 -1;37665 -1;42399 -2;39977 -1;42560 -2;42650 -1;43395 -2;34429 -1;42412 -1;46864 -1;45746 -1;46895 -2;46947 -1;47169 -2;34470 -1;42587 -1;45905 -1;47366 -1;47401 -1;47614 -2;36698 -1;43405 -1;47252 -1;47629 -1;47765 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15457 B17664.74;30668 B17664.59;34429 B17664.60;34470 B17664.2;36698 B17664.4;37645 B17664.35;42399 B17664.37;42560 B17664.6;43395 B17664.8;37665 B17664.61;42412 B17664.62;42587 B17664.10;43405 B17664.12;42399 B17664.39;46864 B17664.41;46895 B17664.14;47169 B17664.16;39977 B17664.51;45746 B17664.53;45905 B17664.18;47252 B17664.63;42560 B17664.43;46895 B17664.45;47366 B17664.22;47614 B17664.24;42650 B17664.55;46947 B17664.57;47401 B17664.26;47629 B17664.65;43395 B17664.47;47169 B17664.49;47614 B17664.30;47765 B17664.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15454 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1251179) 67108864, degreeTerms% "15454 1;15456 -1;30692 -1;37665 -1;37689 -1;42412 -2;39998 -1;42587 -1;42662 -2;43405 -2;34429 -1;42399 -1;46864 -1;45746 -1;46895 -1;46947 -2;47169 -2;34514 -1;42650 -1;45952 -1;47401 -1;47431 -1;47629 -2;36698 -1;43395 -1;47252 -1;47614 -1;47765 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15456 B17664.74;30692 B17664.75;34429 B17664.60;34514 B17664.3;36698 B17664.4;37665 B17664.76;42399 B17664.37;42650 B17664.7;43395 B17664.8;37689 B17664.71;42412 B17664.62;42662 B17664.11;43405 B17664.12;42412 B17664.40;46864 B17664.41;46947 B17664.15;47169 B17664.16;39998 B17664.52;45746 B17664.53;45952 B17664.19;47252 B17664.63;42587 B17664.44;46895 B17664.45;47401 B17664.67;47614 B17664.24;42662 B17664.56;46947 B17664.57;47431 B17664.27;47629 B17664.65;43405 B17664.48;47169 B17664.49;47629 B17664.31;47765 B17664.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15454 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-520149) 33554432, degreeTerms% "15454 1;15455 -1;31174 -1;39977 -1;39998 -1;45746 -1;44336 -1;45905 -2;45952 -2;47252 -2;34470 -1;42560 -1;42587 -1;46895 -1;47366 -1;47401 -2;47614 -2;34514 -1;42650 -1;42662 -1;46947 -1;47431 -1;47629 -2;36698 -1;43395 -1;43405 -1;47169 -1;47765 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15455 B17664.74;31174 B17664.1;34470 B17664.2;34514 B17664.3;36698 B17664.4;39977 B17664.5;42560 B17664.6;42650 B17664.7;43395 B17664.8;39998 B17664.9;42587 B17664.10;42662 B17664.11;43405 B17664.12;45746 B17664.13;46895 B17664.14;46947 B17664.15;47169 B17664.16;44336 B17664.66;45905 B17664.18;45952 B17664.19;47252 B17664.63;45905 B17664.21;47366 B17664.22;47401 B17664.67;47614 B17664.24;45952 B17664.25;47401 B17664.26;47431 B17664.27;47629 B17664.65;47252 B17664.29;47614 B17664.30;47629 B17664.31;47765 B17664.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15458 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1100595) 67108864, degreeTerms% "15458 1;15463 -1;30669 -1;34430 -1;34471 -1;36699 -1;37647 -2;42400 -2;42562 -2;43396 -2;42403 -1;46865 -1;46896 -1;47170 -1;39978 -1;45747 -1;45906 -1;47254 -1;42569 -2;46903 -2;47369 -2;47617 -2;43398 -1;47172 -1;47618 -1;47766 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15463 B17664.0;30669 B17664.59;34430 B17664.60;34471 B17664.2;36699 B17664.4;37647 B17664.35;42400 B17664.37;42562 B17664.6;43396 B17664.8;37647 B17664.61;42400 B17664.62;42562 B17664.10;43396 B17664.12;42403 B17664.39;46865 B17664.41;46896 B17664.14;47170 B17664.16;39978 B17664.51;45747 B17664.53;45906 B17664.18;47254 B17664.63;42569 B17664.43;46903 B17664.45;47369 B17664.22;47617 B17664.24;42569 B17664.55;46903 B17664.57;47369 B17664.26;47617 B17664.28;43398 B17664.47;47172 B17664.49;47618 B17664.30;47766 B17664.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15458 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1099127) 67108864, degreeTerms% "15458 1;15462 -1;30693 -1;34430 -1;34515 -1;36699 -1;37671 -2;42400 -2;42653 -2;43396 -2;42415 -1;46865 -1;46948 -1;47170 -1;40000 -1;45747 -1;45953 -1;47254 -1;42597 -2;46903 -2;47410 -2;47617 -2;43408 -1;47172 -1;47631 -1;47766 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15462 B17664.0;30693 B17664.75;34430 B17664.60;34515 B17664.3;36699 B17664.4;37671 B17664.76;42400 B17664.37;42653 B17664.7;43396 B17664.8;37671 B17664.77;42400 B17664.62;42653 B17664.11;43396 B17664.12;42415 B17664.40;46865 B17664.41;46948 B17664.15;47170 B17664.16;40000 B17664.52;45747 B17664.53;45953 B17664.19;47254 B17664.63;42597 B17664.44;46903 B17664.45;47410 B17664.67;47617 B17664.24;42597 B17664.56;46903 B17664.57;47410 B17664.78;47617 B17664.28;43408 B17664.48;47172 B17664.49;47631 B17664.31;47766 B17664.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15458 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-279331) 16777216, degreeTerms% "15458 1;15461 -1;31175 -1;34471 -1;34515 -1;36699 -1;39982 -2;42562 -2;42653 -2;43396 -2;45749 -1;46896 -1;46948 -1;47170 -1;44337 -1;45906 -1;45953 -1;47254 -1;45914 -2;47369 -2;47410 -2;47617 -2;47255 -1;47618 -1;47631 -1;47766 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15461 B17664.0;31175 B17664.1;34471 B17664.2;34515 B17664.3;36699 B17664.4;39982 B17664.5;42562 B17664.6;42653 B17664.7;43396 B17664.8;39982 B17664.9;42562 B17664.10;42653 B17664.11;43396 B17664.12;45749 B17664.13;46896 B17664.14;46948 B17664.15;47170 B17664.16;44337 B17664.66;45906 B17664.18;45953 B17664.19;47254 B17664.63;45914 B17664.21;47369 B17664.22;47410 B17664.67;47617 B17664.24;45914 B17664.25;47369 B17664.26;47410 B17664.78;47617 B17664.28;47255 B17664.29;47618 B17664.30;47631 B17664.31;47766 B17664.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15458 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-872999) 67108864, degreeTerms% "15458 1;15460 -1;30672 -1;37647 -1;37671 -1;42400 -1;39982 -1;42562 -1;42653 -1;43396 -1;34433 -1;42403 -1;42415 -1;46865 -1;45749 -1;46896 -1;46948 -1;47170 -1;34478 -1;42569 -1;42597 -1;46903 -1;45914 -1;47369 -1;47410 -1;47617 -1;36701 -1;43398 -1;43408 -1;47172 -1;47255 -1;47618 -1;47631 -1;47766 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15460 B17664.33;30672 B17664.34;37647 B17664.35;37671 B17664.76;42400 B17664.37;39982 B17664.5;42562 B17664.6;42653 B17664.7;43396 B17664.8;34433 B17664.38;42403 B17664.39;42415 B17664.40;46865 B17664.41;45749 B17664.13;46896 B17664.14;46948 B17664.15;47170 B17664.16;34478 B17664.42;42569 B17664.43;42597 B17664.44;46903 B17664.45;45914 B17664.21;47369 B17664.22;47410 B17664.67;47617 B17664.24;36701 B17664.46;43398 B17664.47;43408 B17664.48;47172 B17664.49;47255 B17664.29;47618 B17664.30;47631 B17664.31;47766 B17664.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17680
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17696

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15458 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-872999) 67108864, degreeTerms% "15458 1;15460 -1;30672 -1;37647 -1;37671 -1;42400 -1;39982 -1;42562 -1;42653 -1;43396 -1;34433 -1;42403 -1;42415 -1;46865 -1;45749 -1;46896 -1;46948 -1;47170 -1;34478 -1;42569 -1;42597 -1;46903 -1;45914 -1;47369 -1;47410 -1;47617 -1;36701 -1;43398 -1;43408 -1;47172 -1;47255 -1;47618 -1;47631 -1;47766 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15460 B17664.33;30672 B17664.34;37647 B17664.35;37671 B17664.76;42400 B17664.37;39982 B17664.5;42562 B17664.6;42653 B17664.7;43396 B17664.8;34433 B17664.38;42403 B17664.39;42415 B17664.40;46865 B17664.41;45749 B17664.13;46896 B17664.14;46948 B17664.15;47170 B17664.16;34478 B17664.42;42569 B17664.43;42597 B17664.44;46903 B17664.45;45914 B17664.21;47369 B17664.22;47410 B17664.67;47617 B17664.24;36701 B17664.46;43398 B17664.47;43408 B17664.48;47172 B17664.49;47255 B17664.29;47618 B17664.30;47631 B17664.31;47766 B17664.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15458 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1308635) 67108864, degreeTerms% "15458 1;15459 -1;31177 -1;39978 -1;40000 -1;45747 -1;44337 -1;45906 -1;45953 -1;47254 -1;34478 -2;42569 -2;42597 -2;46903 -2;45914 -2;47369 -2;47410 -2;47617 -2;36701 -1;43398 -1;43408 -1;47172 -1;47255 -1;47618 -1;47631 -1;47766 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15459 B17664.0;31177 B17664.50;39978 B17664.51;40000 B17664.52;45747 B17664.53;44337 B17664.66;45906 B17664.18;45953 B17664.19;47254 B17664.63;34478 B17664.42;42569 B17664.43;42597 B17664.44;46903 B17664.45;45914 B17664.21;47369 B17664.22;47410 B17664.67;47617 B17664.24;34478 B17664.54;42569 B17664.55;42597 B17664.56;46903 B17664.57;45914 B17664.25;47369 B17664.26;47410 B17664.78;47617 B17664.28;36701 B17664.46;43398 B17664.47;43408 B17664.48;47172 B17664.49;47255 B17664.29;47618 B17664.30;47631 B17664.31;47766 B17664.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15464 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1056565) 67108864, degreeTerms% "15464 1;15470 -1;30670 -1;34431 -1;34472 -1;36700 -1;37648 -1;42401 -1;42563 -1;43397 -1;37666 -1;42413 -1;42588 -1;43407 -1;42407 -1;46867 -1;46898 -1;47171 -1;39947 -1;45737 -1;45886 -1;47253 -1;42565 -1;46899 -1;47367 -1;47616 -1;42624 -1;46930 -1;47377 -1;47630 -1;43401 -1;47175 -1;47622 -1;47767 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15470 B17664.0;30670 B17664.59;34431 B17664.60;34472 B17664.2;36700 B17664.4;37648 B17664.35;42401 B17664.37;42563 B17664.6;43397 B17664.8;37666 B17664.61;42413 B17664.62;42588 B17664.10;43407 B17664.12;42407 B17664.39;46867 B17664.41;46898 B17664.14;47171 B17664.16;39947 B17664.51;45737 B17664.53;45886 B17664.18;47253 B17664.20;42565 B17664.43;46899 B17664.45;47367 B17664.22;47616 B17664.24;42624 B17664.55;46930 B17664.57;47377 B17664.26;47630 B17664.28;43401 B17664.47;47175 B17664.49;47622 B17664.30;47767 B17664.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15464 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1259045) 67108864, degreeTerms% "15464 1;15469 -1;30694 -1;34431 -1;34516 -1;36700 -1;37673 -1;42401 -1;42654 -1;43397 -1;37690 -1;42413 -1;42663 -1;43407 -1;42421 -1;46867 -1;46949 -1;47171 -1;39960 -1;45737 -1;45947 -1;47253 -1;42591 -1;46899 -1;47406 -1;47616 -1;42635 -1;46930 -1;47427 -1;47630 -1;43412 -1;47175 -1;47635 -1;47767 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15469 B17664.0;30694 B17664.75;34431 B17664.60;34516 B17664.3;36700 B17664.4;37673 B17664.76;42401 B17664.37;42654 B17664.7;43397 B17664.8;37690 B17664.71;42413 B17664.62;42663 B17664.11;43407 B17664.12;42421 B17664.40;46867 B17664.41;46949 B17664.15;47171 B17664.16;39960 B17664.52;45737 B17664.53;45947 B17664.19;47253 B17664.20;42591 B17664.44;46899 B17664.45;47406 B17664.67;47616 B17664.24;42635 B17664.56;46930 B17664.57;47427 B17664.78;47630 B17664.28;43412 B17664.48;47175 B17664.49;47635 B17664.31;47767 B17664.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15464 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-471973) 33554432, degreeTerms% "15464 1;15468 -1;31176 -1;34472 -1;34516 -1;36700 -1;39983 -1;42563 -1;42654 -1;43397 -1;39999 -1;42588 -1;42663 -1;43407 -1;45754 -1;46898 -1;46949 -1;47171 -1;44325 -1;45886 -1;45947 -1;47253 -1;45909 -1;47367 -1;47406 -1;47616 -1;45937 -1;47377 -1;47427 -1;47630 -1;47258 -1;47622 -1;47635 -1;47767 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15468 B17664.0;31176 B17664.1;34472 B17664.2;34516 B17664.3;36700 B17664.4;39983 B17664.5;42563 B17664.6;42654 B17664.7;43397 B17664.8;39999 B17664.9;42588 B17664.10;42663 B17664.11;43407 B17664.12;45754 B17664.13;46898 B17664.14;46949 B17664.15;47171 B17664.16;44325 B17664.17;45886 B17664.18;45947 B17664.19;47253 B17664.20;45909 B17664.21;47367 B17664.22;47406 B17664.67;47616 B17664.24;45937 B17664.25;47377 B17664.26;47427 B17664.78;47630 B17664.28;47258 B17664.29;47622 B17664.30;47635 B17664.31;47767 B17664.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15464 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-935643) 67108864, degreeTerms% "15464 1;15467 -1;30675 -1;37648 -1;37673 -1;42401 -1;39983 -1;42563 -1;42654 -1;43397 -1;34437 -1;42407 -1;42421 -1;46867 -1;45754 -1;46898 -1;46949 -1;47171 -1;34474 -1;42565 -1;42591 -1;46899 -1;45909 -1;47367 -1;47406 -1;47616 -1;36704 -1;43401 -1;43412 -1;47175 -1;47258 -1;47622 -1;47635 -1;47767 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15467 B17664.0;30675 B17664.34;37648 B17664.35;37673 B17664.76;42401 B17664.37;39983 B17664.5;42563 B17664.6;42654 B17664.7;43397 B17664.8;34437 B17664.38;42407 B17664.39;42421 B17664.40;46867 B17664.41;45754 B17664.13;46898 B17664.14;46949 B17664.15;47171 B17664.16;34474 B17664.42;42565 B17664.43;42591 B17664.44;46899 B17664.45;45909 B17664.21;47367 B17664.22;47406 B17664.67;47616 B17664.24;36704 B17664.46;43401 B17664.47;43412 B17664.48;47175 B17664.49;47258 B17664.29;47622 B17664.30;47635 B17664.31;47767 B17664.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15464 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-437197) 33554432, degreeTerms% "15464 1;15466 -1;30695 -1;37666 -1;37690 -1;42413 -1;39999 -1;42588 -1;42663 -1;43407 -1;34437 -1;42407 -1;42421 -1;46867 -1;45754 -1;46898 -1;46949 -1;47171 -1;34501 -1;42624 -1;42635 -1;46930 -1;45937 -1;47377 -1;47427 -1;47630 -1;36704 -1;43401 -1;43412 -1;47175 -1;47258 -1;47622 -1;47635 -1;47767 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15466 B17664.0;30695 B17664.70;37666 B17664.61;37690 B17664.71;42413 B17664.62;39999 B17664.9;42588 B17664.10;42663 B17664.11;43407 B17664.12;34437 B17664.38;42407 B17664.39;42421 B17664.40;46867 B17664.41;45754 B17664.13;46898 B17664.14;46949 B17664.15;47171 B17664.16;34501 B17664.54;42624 B17664.55;42635 B17664.56;46930 B17664.57;45937 B17664.25;47377 B17664.26;47427 B17664.78;47630 B17664.28;36704 B17664.46;43401 B17664.47;43412 B17664.48;47175 B17664.49;47258 B17664.29;47622 B17664.30;47635 B17664.31;47767 B17664.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15464 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-556969) 33554432, degreeTerms% "15464 1;15465 -1;31155 -1;39947 -1;39960 -1;45737 -1;44325 -1;45886 -1;45947 -1;47253 -1;34474 -1;42565 -1;42591 -1;46899 -1;45909 -1;47367 -1;47406 -1;47616 -1;34501 -1;42624 -1;42635 -1;46930 -1;45937 -1;47377 -1;47427 -1;47630 -1;36704 -1;43401 -1;43412 -1;47175 -1;47258 -1;47622 -1;47635 -1;47767 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15465 B17664.0;31155 B17664.50;39947 B17664.51;39960 B17664.52;45737 B17664.53;44325 B17664.17;45886 B17664.18;45947 B17664.19;47253 B17664.20;34474 B17664.42;42565 B17664.43;42591 B17664.44;46899 B17664.45;45909 B17664.21;47367 B17664.22;47406 B17664.67;47616 B17664.24;34501 B17664.54;42624 B17664.55;42635 B17664.56;46930 B17664.57;45937 B17664.25;47377 B17664.26;47427 B17664.78;47630 B17664.28;36704 B17664.46;43401 B17664.47;43412 B17664.48;47175 B17664.49;47258 B17664.29;47622 B17664.30;47635 B17664.31;47767 B17664.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15471 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (644053) 67108864, degreeTerms% "15471 1;15473 -1;30673 -1;34434 -1;34479 -1;36702 -1;37650 -1;42404 -3;42572 -2;43399 -3;37668 -1;42594 -2;46868 -1;46904 -3;47173 -2;39984 -1;45750 -1;45915 -1;47257 -1;47374 -1;47621 -3;47403 -1;47768 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15473 B17664.79;30673 B17664.59;34434 B17664.60;34479 B17664.2;36702 B17664.4;37650 B17664.35;42404 B17664.37;42572 B17664.6;43399 B17664.8;37668 B17664.61;42404 B17664.80;42594 B17664.10;43399 B17664.81;42404 B17664.39;46868 B17664.41;46904 B17664.14;47173 B17664.16;39984 B17664.51;45750 B17664.53;45915 B17664.18;47257 B17664.63;42572 B17664.43;46904 B17664.45;47374 B17664.22;47621 B17664.24;42594 B17664.55;46904 B17664.82;47403 B17664.26;47621 B17664.83;43399 B17664.47;47173 B17664.49;47621 B17664.30;47768 B17664.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15471 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (644053) 67108864, degreeTerms% "15471 1;15473 -1;30673 -1;34434 -1;34479 -1;36702 -1;37668 -1;42404 -3;42594 -2;43399 -3;37650 -1;42572 -2;46868 -1;46904 -3;47173 -2;39984 -1;45750 -1;45915 -1;47257 -1;47403 -1;47621 -3;47374 -1;47768 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15473 B17664.79;30673 B17664.59;34434 B17664.60;34479 B17664.2;36702 B17664.4;37650 B17664.35;42404 B17664.37;42572 B17664.6;43399 B17664.8;37668 B17664.61;42404 B17664.80;42594 B17664.10;43399 B17664.81;42404 B17664.39;46868 B17664.41;46904 B17664.14;47173 B17664.16;39984 B17664.51;45750 B17664.53;45915 B17664.18;47257 B17664.63;42572 B17664.43;46904 B17664.45;47374 B17664.22;47621 B17664.24;42594 B17664.55;46904 B17664.82;47403 B17664.26;47621 B17664.83;43399 B17664.47;47173 B17664.49;47621 B17664.30;47768 B17664.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15471 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-8715979) 67108864, degreeTerms% "15471 1;15472 -1;31178 -1;34479 -2;36702 -1;39984 -2;42572 -2;42594 -2;43399 -2;45750 -1;46904 -2;47173 -1;44338 -1;45915 -4;47257 -2;47374 -2;47403 -2;47621 -4;47768 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15472 B17664.74;31178 B17664.1;34479 B17664.2;34479 B17664.84;36702 B17664.4;39984 B17664.5;42572 B17664.6;42594 B17664.7;43399 B17664.8;39984 B17664.85;42594 B17664.10;42572 B17664.11;43399 B17664.81;45750 B17664.13;46904 B17664.14;46904 B17664.86;47173 B17664.16;44338 B17664.66;45915 B17664.18;45915 B17664.87;47257 B17664.63;45915 B17664.21;47374 B17664.22;47403 B17664.23;47621 B17664.24;45915 B17664.88;47403 B17664.26;47374 B17664.27;47621 B17664.83;47257 B17664.29;47621 B17664.30;47621 B17664.89;47768 B17664.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15471 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (644053) 67108864, degreeTerms% "15471 1;15473 -1;30673 -1;37650 -1;37668 -1;42404 -3;39984 -1;42572 -2;42594 -2;43399 -3;34434 -1;46868 -1;45750 -1;46904 -3;47173 -2;34479 -1;45915 -1;47374 -1;47403 -1;47621 -3;36702 -1;47257 -1;47768 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15473 B17664.79;30673 B17664.59;34434 B17664.60;34479 B17664.2;36702 B17664.4;37650 B17664.35;42404 B17664.37;42572 B17664.6;43399 B17664.8;37668 B17664.61;42404 B17664.80;42594 B17664.10;43399 B17664.81;42404 B17664.39;46868 B17664.41;46904 B17664.14;47173 B17664.16;39984 B17664.51;45750 B17664.53;45915 B17664.18;47257 B17664.63;42572 B17664.43;46904 B17664.45;47374 B17664.22;47621 B17664.24;42594 B17664.55;46904 B17664.82;47403 B17664.26;47621 B17664.83;43399 B17664.47;47173 B17664.49;47621 B17664.30;47768 B17664.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15471 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (644053) 67108864, degreeTerms% "15471 1;15473 -1;30673 -1;37668 -1;37650 -1;42404 -3;39984 -1;42594 -2;42572 -2;43399 -3;34434 -1;46868 -1;45750 -1;46904 -3;47173 -2;34479 -1;45915 -1;47403 -1;47374 -1;47621 -3;36702 -1;47257 -1;47768 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15473 B17664.79;30673 B17664.59;34434 B17664.60;34479 B17664.2;36702 B17664.4;37650 B17664.35;42404 B17664.37;42572 B17664.6;43399 B17664.8;37668 B17664.61;42404 B17664.80;42594 B17664.10;43399 B17664.81;42404 B17664.39;46868 B17664.41;46904 B17664.14;47173 B17664.16;39984 B17664.51;45750 B17664.53;45915 B17664.18;47257 B17664.63;42572 B17664.43;46904 B17664.45;47374 B17664.22;47621 B17664.24;42594 B17664.55;46904 B17664.82;47403 B17664.26;47621 B17664.83;43399 B17664.47;47173 B17664.49;47621 B17664.30;47768 B17664.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15471 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-8715979) 67108864, degreeTerms% "15471 1;15472 -1;31178 -1;39984 -2;45750 -1;44338 -1;45915 -4;47257 -2;34479 -2;42572 -2;42594 -2;46904 -2;47374 -2;47403 -2;47621 -4;36702 -1;43399 -2;47173 -1;47768 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15472 B17664.74;31178 B17664.1;34479 B17664.2;34479 B17664.84;36702 B17664.4;39984 B17664.5;42572 B17664.6;42594 B17664.7;43399 B17664.8;39984 B17664.85;42594 B17664.10;42572 B17664.11;43399 B17664.81;45750 B17664.13;46904 B17664.14;46904 B17664.86;47173 B17664.16;44338 B17664.66;45915 B17664.18;45915 B17664.87;47257 B17664.63;45915 B17664.21;47374 B17664.22;47403 B17664.23;47621 B17664.24;45915 B17664.88;47403 B17664.26;47374 B17664.27;47621 B17664.83;47257 B17664.29;47621 B17664.30;47621 B17664.89;47768 B17664.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15474 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-455565) 67108864, degreeTerms% "15474 1;15480 -1;30674 -1;34435 -1;34480 -1;36703 -1;37651 -1;42405 -1;42573 -1;43400 -1;37672 -1;42416 -1;42598 -1;43410 -1;42410 -1;46870 -1;46905 -1;47174 -1;39956 -1;45740 -1;45912 -1;47256 -1;42566 -1;46900 -1;47372 -1;47620 -1;42632 -1;46931 -1;47408 -1;47632 -1;43402 -1;47176 -1;47625 -1;47769 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15480 B17664.0;30674 B17664.59;34435 B17664.60;34480 B17664.2;36703 B17664.4;37651 B17664.35;42405 B17664.37;42573 B17664.6;43400 B17664.8;37672 B17664.61;42416 B17664.62;42598 B17664.10;43410 B17664.12;42410 B17664.39;46870 B17664.41;46905 B17664.14;47174 B17664.16;39956 B17664.51;45740 B17664.90;45912 B17664.18;47256 B17664.63;42566 B17664.43;46900 B17664.45;47372 B17664.64;47620 B17664.24;42632 B17664.55;46931 B17664.82;47408 B17664.26;47632 B17664.65;43402 B17664.47;47176 B17664.49;47625 B17664.30;47769 B17664.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15474 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-352717) 33554432, degreeTerms% "15474 1;15479 -1;30681 -1;34435 -1;34487 -1;36703 -1;37669 -1;42405 -1;42605 -1;43400 -1;37679 -1;42416 -1;42608 -1;43410 -1;42418 -1;46870 -1;46922 -1;47174 -1;39951 -1;45740 -1;45893 -1;47256 -1;42590 -1;46900 -1;47380 -1;47620 -1;42627 -1;46931 -1;47388 -1;47632 -1;43411 -1;47176 -1;47634 -1;47769 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15479 B17664.0;30681 B17664.75;34435 B17664.60;34487 B17664.3;36703 B17664.4;37669 B17664.76;42405 B17664.37;42605 B17664.7;43400 B17664.8;37679 B17664.71;42416 B17664.62;42608 B17664.11;43410 B17664.12;42418 B17664.40;46870 B17664.41;46922 B17664.15;47174 B17664.16;39951 B17664.52;45740 B17664.90;45893 B17664.19;47256 B17664.63;42590 B17664.44;46900 B17664.45;47380 B17664.23;47620 B17664.24;42627 B17664.56;46931 B17664.82;47388 B17664.27;47632 B17664.65;43411 B17664.48;47176 B17664.49;47634 B17664.31;47769 B17664.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17696
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17712

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15474 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-119261) 4194304, degreeTerms% "15474 1;15478 -1;31179 -1;34480 -1;34487 -1;36703 -1;39985 -1;42573 -1;42605 -1;43400 -1;40001 -1;42598 -1;42608 -1;43410 -1;45755 -1;46905 -1;46922 -1;47174 -1;44326 -1;45912 -1;45893 -1;47256 -1;45910 -1;47372 -1;47380 -1;47620 -1;45938 -1;47408 -1;47388 -1;47632 -1;47260 -1;47625 -1;47634 -1;47769 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15478 B17664.0;31179 B17664.1;34480 B17664.2;34487 B17664.3;36703 B17664.4;39985 B17664.5;42573 B17664.6;42605 B17664.7;43400 B17664.8;40001 B17664.9;42598 B17664.10;42608 B17664.11;43410 B17664.12;45755 B17664.13;46905 B17664.14;46922 B17664.15;47174 B17664.16;44326 B17664.91;45912 B17664.18;45893 B17664.19;47256 B17664.63;45910 B17664.21;47372 B17664.64;47380 B17664.23;47620 B17664.24;45938 B17664.88;47408 B17664.26;47388 B17664.27;47632 B17664.65;47260 B17664.29;47625 B17664.30;47634 B17664.31;47769 B17664.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15474 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-303675) 33554432, degreeTerms% "15474 1;15477 -1;30676 -1;37651 -1;37669 -1;42405 -1;39985 -1;42573 -1;42605 -1;43400 -1;34438 -1;42410 -1;42418 -1;46870 -1;45755 -1;46905 -1;46922 -1;47174 -1;34475 -1;42566 -1;42590 -1;46900 -1;45910 -1;47372 -1;47380 -1;47620 -1;36705 -1;43402 -1;43411 -1;47176 -1;47260 -1;47625 -1;47634 -1;47769 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15477 B17664.0;30676 B17664.34;37651 B17664.35;37669 B17664.76;42405 B17664.37;39985 B17664.5;42573 B17664.6;42605 B17664.7;43400 B17664.8;34438 B17664.38;42410 B17664.39;42418 B17664.40;46870 B17664.41;45755 B17664.13;46905 B17664.14;46922 B17664.15;47174 B17664.16;34475 B17664.42;42566 B17664.43;42590 B17664.44;46900 B17664.45;45910 B17664.21;47372 B17664.64;47380 B17664.23;47620 B17664.24;36705 B17664.46;43402 B17664.47;43411 B17664.48;47176 B17664.49;47260 B17664.29;47625 B17664.30;47634 B17664.31;47769 B17664.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15474 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-728039) 67108864, degreeTerms% "15474 1;15476 -1;30696 -1;37672 -1;37679 -1;42416 -1;40001 -1;42598 -1;42608 -1;43410 -1;34438 -1;42410 -1;42418 -1;46870 -1;45755 -1;46905 -1;46922 -1;47174 -1;34502 -1;42632 -1;42627 -1;46931 -1;45938 -1;47408 -1;47388 -1;47632 -1;36705 -1;43402 -1;43411 -1;47176 -1;47260 -1;47625 -1;47634 -1;47769 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15476 B17664.0;30696 B17664.70;37672 B17664.61;37679 B17664.71;42416 B17664.62;40001 B17664.9;42598 B17664.10;42608 B17664.11;43410 B17664.12;34438 B17664.38;42410 B17664.39;42418 B17664.40;46870 B17664.41;45755 B17664.13;46905 B17664.14;46922 B17664.15;47174 B17664.16;34502 B17664.92;42632 B17664.55;42627 B17664.56;46931 B17664.82;45938 B17664.88;47408 B17664.26;47388 B17664.27;47632 B17664.65;36705 B17664.46;43402 B17664.47;43411 B17664.48;47176 B17664.49;47260 B17664.29;47625 B17664.30;47634 B17664.31;47769 B17664.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15474 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1010537) 67108864, degreeTerms% "15474 1;15475 -1;31156 -1;39956 -1;39951 -1;45740 -1;44326 -1;45912 -1;45893 -1;47256 -1;34475 -1;42566 -1;42590 -1;46900 -1;45910 -1;47372 -1;47380 -1;47620 -1;34502 -1;42632 -1;42627 -1;46931 -1;45938 -1;47408 -1;47388 -1;47632 -1;36705 -1;43402 -1;43411 -1;47176 -1;47260 -1;47625 -1;47634 -1;47769 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15475 B17664.0;31156 B17664.93;39956 B17664.51;39951 B17664.52;45740 B17664.90;44326 B17664.91;45912 B17664.18;45893 B17664.19;47256 B17664.63;34475 B17664.42;42566 B17664.43;42590 B17664.44;46900 B17664.45;45910 B17664.21;47372 B17664.64;47380 B17664.23;47620 B17664.24;34502 B17664.92;42632 B17664.55;42627 B17664.56;46931 B17664.82;45938 B17664.88;47408 B17664.26;47388 B17664.27;47632 B17664.65;36705 B17664.46;43402 B17664.47;43411 B17664.48;47176 B17664.49;47260 B17664.29;47625 B17664.30;47634 B17664.31;47769 B17664.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15481 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-315163) 33554432, degreeTerms% "15481 1;15484 -1;30677 -1;34439 -1;34476 -1;36706 -1;37652 -1;42411 -2;42567 -2;43403 -2;37674 -1;42422 -1;42592 -1;43414 -1;46871 -1;46902 -2;47177 -2;39964 -1;45752 -1;45908 -1;47259 -1;47371 -1;47624 -2;42639 -1;46943 -1;47405 -1;47636 -1;47770 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15484 B17664.74;30677 B17664.59;34439 B17664.60;34476 B17664.2;36706 B17664.4;37652 B17664.35;42411 B17664.37;42567 B17664.6;43403 B17664.8;37674 B17664.61;42422 B17664.62;42592 B17664.10;43414 B17664.12;42411 B17664.39;46871 B17664.41;46902 B17664.14;47177 B17664.16;39964 B17664.51;45752 B17664.53;45908 B17664.18;47259 B17664.63;42567 B17664.43;46902 B17664.45;47371 B17664.22;47624 B17664.24;42639 B17664.55;46943 B17664.57;47405 B17664.26;47636 B17664.65;43403 B17664.47;47177 B17664.49;47624 B17664.30;47770 B17664.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15481 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-60077) 67108864, degreeTerms% "15481 1;15483 -1;30697 -1;34439 -1;34507 -1;36706 -1;37674 -1;42411 -1;42639 -1;43403 -1;37691 -1;42422 -2;42642 -2;43414 -2;46871 -1;46943 -2;47177 -2;39968 -1;45752 -1;45930 -1;47259 -1;42592 -1;46902 -1;47405 -1;47624 -1;47422 -1;47636 -2;47770 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15483 B17664.74;30697 B17664.75;34439 B17664.60;34507 B17664.3;36706 B17664.4;37674 B17664.76;42411 B17664.37;42639 B17664.7;43403 B17664.8;37691 B17664.71;42422 B17664.62;42642 B17664.11;43414 B17664.12;42422 B17664.40;46871 B17664.41;46943 B17664.15;47177 B17664.16;39968 B17664.52;45752 B17664.53;45930 B17664.19;47259 B17664.63;42592 B17664.44;46902 B17664.45;47405 B17664.67;47624 B17664.24;42642 B17664.56;46943 B17664.57;47422 B17664.27;47636 B17664.65;43414 B17664.48;47177 B17664.49;47636 B17664.31;47770 B17664.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15481 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-49193) 4194304, degreeTerms% "15481 1;15482 -1;31162 -1;34476 -1;34507 -1;36706 -1;39964 -1;42567 -1;42639 -1;43403 -1;39968 -1;42592 -1;42642 -1;43414 -1;45752 -1;46902 -1;46943 -1;47177 -1;44318 -1;45908 -2;45930 -2;47259 -2;47371 -1;47405 -2;47624 -2;47422 -1;47636 -2;47770 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15482 B17664.74;31162 B17664.1;34476 B17664.2;34507 B17664.3;36706 B17664.4;39964 B17664.5;42567 B17664.6;42639 B17664.7;43403 B17664.8;39968 B17664.9;42592 B17664.10;42642 B17664.11;43414 B17664.12;45752 B17664.13;46902 B17664.14;46943 B17664.15;47177 B17664.16;44318 B17664.66;45908 B17664.18;45930 B17664.19;47259 B17664.63;45908 B17664.21;47371 B17664.22;47405 B17664.67;47624 B17664.24;45930 B17664.25;47405 B17664.26;47422 B17664.27;47636 B17664.65;47259 B17664.29;47624 B17664.30;47636 B17664.31;47770 B17664.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15481 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-315163) 33554432, degreeTerms% "15481 1;15484 -1;30677 -1;37652 -1;37674 -1;42411 -2;39964 -1;42567 -2;42639 -1;43403 -2;34439 -1;42422 -1;46871 -1;45752 -1;46902 -2;46943 -1;47177 -2;34476 -1;42592 -1;45908 -1;47371 -1;47405 -1;47624 -2;36706 -1;43414 -1;47259 -1;47636 -1;47770 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15484 B17664.74;30677 B17664.59;34439 B17664.60;34476 B17664.2;36706 B17664.4;37652 B17664.35;42411 B17664.37;42567 B17664.6;43403 B17664.8;37674 B17664.61;42422 B17664.62;42592 B17664.10;43414 B17664.12;42411 B17664.39;46871 B17664.41;46902 B17664.14;47177 B17664.16;39964 B17664.51;45752 B17664.53;45908 B17664.18;47259 B17664.63;42567 B17664.43;46902 B17664.45;47371 B17664.22;47624 B17664.24;42639 B17664.55;46943 B17664.57;47405 B17664.26;47636 B17664.65;43403 B17664.47;47177 B17664.49;47624 B17664.30;47770 B17664.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15481 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-60077) 67108864, degreeTerms% "15481 1;15483 -1;30697 -1;37674 -1;37691 -1;42422 -2;39968 -1;42592 -1;42642 -2;43414 -2;34439 -1;42411 -1;46871 -1;45752 -1;46902 -1;46943 -2;47177 -2;34507 -1;42639 -1;45930 -1;47405 -1;47422 -1;47636 -2;36706 -1;43403 -1;47259 -1;47624 -1;47770 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15483 B17664.74;30697 B17664.75;34439 B17664.60;34507 B17664.3;36706 B17664.4;37674 B17664.76;42411 B17664.37;42639 B17664.7;43403 B17664.8;37691 B17664.71;42422 B17664.62;42642 B17664.11;43414 B17664.12;42422 B17664.40;46871 B17664.41;46943 B17664.15;47177 B17664.16;39968 B17664.52;45752 B17664.53;45930 B17664.19;47259 B17664.63;42592 B17664.44;46902 B17664.45;47405 B17664.67;47624 B17664.24;42642 B17664.56;46943 B17664.57;47422 B17664.27;47636 B17664.65;43414 B17664.48;47177 B17664.49;47636 B17664.31;47770 B17664.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15481 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-49193) 4194304, degreeTerms% "15481 1;15482 -1;31162 -1;39964 -1;39968 -1;45752 -1;44318 -1;45908 -2;45930 -2;47259 -2;34476 -1;42567 -1;42592 -1;46902 -1;47371 -1;47405 -2;47624 -2;34507 -1;42639 -1;42642 -1;46943 -1;47422 -1;47636 -2;36706 -1;43403 -1;43414 -1;47177 -1;47770 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15482 B17664.74;31162 B17664.1;34476 B17664.2;34507 B17664.3;36706 B17664.4;39964 B17664.5;42567 B17664.6;42639 B17664.7;43403 B17664.8;39968 B17664.9;42592 B17664.10;42642 B17664.11;43414 B17664.12;45752 B17664.13;46902 B17664.14;46943 B17664.15;47177 B17664.16;44318 B17664.66;45908 B17664.18;45930 B17664.19;47259 B17664.63;45908 B17664.21;47371 B17664.22;47405 B17664.67;47624 B17664.24;45930 B17664.25;47405 B17664.26;47422 B17664.27;47636 B17664.65;47259 B17664.29;47624 B17664.30;47636 B17664.31;47770 B17664.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15485 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-33615) 8388608, degreeTerms% "15485 1;15490 -1;30679 -1;34441 -1;34482 -1;36708 -1;37675 -2;42423 -2;42599 -2;43417 -2;42439 -1;46879 -1;46918 -1;47180 -1;39943 -1;45736 -1;45884 -1;47252 -1;42620 -2;46926 -2;47375 -2;47629 -2;43423 -1;47185 -1;47640 -1;47771 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15490 B17664.0;30679 B17664.59;34441 B17664.60;34482 B17664.2;36708 B17664.4;37675 B17664.35;42423 B17664.37;42599 B17664.6;43417 B17664.8;37675 B17664.61;42423 B17664.62;42599 B17664.10;43417 B17664.12;42439 B17664.39;46879 B17664.41;46918 B17664.14;47180 B17664.16;39943 B17664.51;45736 B17664.53;45884 B17664.18;47252 B17664.20;42620 B17664.43;46926 B17664.45;47375 B17664.22;47629 B17664.24;42620 B17664.55;46926 B17664.57;47375 B17664.26;47629 B17664.28;43423 B17664.47;47185 B17664.49;47640 B17664.30;47771 B17664.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15485 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-230157) 33554432, degreeTerms% "15485 1;15489 -1;30699 -1;34441 -1;34518 -1;36708 -1;37692 -2;42423 -2;42664 -2;43417 -2;42451 -1;46879 -1;46953 -1;47180 -1;39953 -1;45736 -1;45945 -1;47252 -1;42629 -2;46926 -2;47423 -2;47629 -2;43427 -1;47185 -1;47647 -1;47771 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15489 B17664.0;30699 B17664.75;34441 B17664.60;34518 B17664.3;36708 B17664.4;37692 B17664.36;42423 B17664.37;42664 B17664.7;43417 B17664.8;37692 B17664.71;42423 B17664.62;42664 B17664.11;43417 B17664.12;42451 B17664.40;46879 B17664.41;46953 B17664.15;47180 B17664.16;39953 B17664.52;45736 B17664.53;45945 B17664.19;47252 B17664.20;42629 B17664.44;46926 B17664.45;47423 B17664.67;47629 B17664.24;42629 B17664.56;46926 B17664.57;47423 B17664.78;47629 B17664.28;43427 B17664.48;47185 B17664.49;47647 B17664.31;47771 B17664.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15485 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-122921) 8388608, degreeTerms% "15485 1;15488 -1;31181 -1;34482 -1;34518 -1;36708 -1;40002 -2;42599 -2;42664 -2;43417 -2;45770 -1;46918 -1;46953 -1;47180 -1;44319 -1;45884 -1;45945 -1;47252 -1;45932 -2;47375 -2;47423 -2;47629 -2;47263 -1;47640 -1;47647 -1;47771 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15488 B17664.0;31181 B17664.1;34482 B17664.2;34518 B17664.3;36708 B17664.4;40002 B17664.5;42599 B17664.6;42664 B17664.7;43417 B17664.8;40002 B17664.9;42599 B17664.10;42664 B17664.11;43417 B17664.12;45770 B17664.13;46918 B17664.14;46953 B17664.15;47180 B17664.16;44319 B17664.17;45884 B17664.18;45945 B17664.19;47252 B17664.20;45932 B17664.21;47375 B17664.22;47423 B17664.67;47629 B17664.24;45932 B17664.25;47375 B17664.26;47423 B17664.78;47629 B17664.28;47263 B17664.29;47640 B17664.30;47647 B17664.31;47771 B17664.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15485 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (347295) 67108864, degreeTerms% "15485 1;15487 -1;30703 -1;37675 -1;37692 -1;42423 -1;40002 -1;42599 -1;42664 -1;43417 -1;34453 -1;42439 -1;42451 -1;46879 -1;45770 -1;46918 -1;46953 -1;47180 -1;34497 -1;42620 -1;42629 -1;46926 -1;45932 -1;47375 -1;47423 -1;47629 -1;36716 -1;43423 -1;43427 -1;47185 -1;47263 -1;47640 -1;47647 -1;47771 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15487 B17664.33;30703 B17664.34;37675 B17664.35;37692 B17664.36;42423 B17664.37;40002 B17664.5;42599 B17664.6;42664 B17664.7;43417 B17664.8;34453 B17664.38;42439 B17664.39;42451 B17664.40;46879 B17664.41;45770 B17664.13;46918 B17664.14;46953 B17664.15;47180 B17664.16;34497 B17664.42;42620 B17664.43;42629 B17664.44;46926 B17664.45;45932 B17664.21;47375 B17664.22;47423 B17664.67;47629 B17664.24;36716 B17664.46;43423 B17664.47;43427 B17664.48;47185 B17664.49;47263 B17664.29;47640 B17664.30;47647 B17664.31;47771 B17664.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (347295) 67108864, degreeTerms% "15485 1;15487 -1;30703 -1;37675 -1;37692 -1;42423 -1;40002 -1;42599 -1;42664 -1;43417 -1;34453 -1;42439 -1;42451 -1;46879 -1;45770 -1;46918 -1;46953 -1;47180 -1;34497 -1;42620 -1;42629 -1;46926 -1;45932 -1;47375 -1;47423 -1;47629 -1;36716 -1;43423 -1;43427 -1;47185 -1;47263 -1;47640 -1;47647 -1;47771 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8157, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15485 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-866997) 67108864, degreeTerms% "15485 1;15486 -1;31150 -1;39943 -1;39953 -1;45736 -1;44319 -1;45884 -1;45945 -1;47252 -1;34497 -2;42620 -2;42629 -2;46926 -2;45932 -2;47375 -2;47423 -2;47629 -2;36716 -1;43423 -1;43427 -1;47185 -1;47263 -1;47640 -1;47647 -1;47771 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15486 B17664.0;31150 B17664.50;39943 B17664.51;39953 B17664.52;45736 B17664.53;44319 B17664.17;45884 B17664.18;45945 B17664.19;47252 B17664.20;34497 B17664.42;42620 B17664.43;42629 B17664.44;46926 B17664.45;45932 B17664.21;47375 B17664.22;47423 B17664.67;47629 B17664.24;34497 B17664.54;42620 B17664.55;42629 B17664.56;46926 B17664.57;45932 B17664.25;47375 B17664.26;47423 B17664.78;47629 B17664.28;36716 B17664.46;43423 B17664.47;43427 B17664.48;47185 B17664.49;47263 B17664.29;47640 B17664.30;47647 B17664.31;47771 B17664.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows17712
end
