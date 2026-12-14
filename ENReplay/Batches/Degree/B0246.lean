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
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskMoves.Rows15744
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P025
public import ENReplay.Keys.P039
public import ENReplay.Keys.P041
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P052
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P072
public import ENReplay.Keys.P073
public import ENReplay.Keys.P074
public import ENReplay.Keys.P075

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows15744

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13472 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1083993) 16777216, degreeTerms% "13472 1;13476 -1;25701 -1;29139 -1;29180 -1;33935 -1;29772 -1;35910 -1;38998 -1;40007 -1;29783 -1;38957 -1;35946 -1;40053 -1;40931 -1;44341 -1;44371 -1;44601 -1;29834 -1;40997 -1;41021 -1;45311 -1;36179 -1;42152 -1;45640 -1;46201 -1;36195 -1;45652 -1;42177 -1;46246 -1;42246 -1;46479 -1;46497 -1;46551 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13476 B15744.0;25701 B15744.1;29139 B15744.2;29180 B15744.3;33935 B15744.4;29772 B15744.5;35910 B15744.6;38998 B15744.7;40007 B15744.8;29783 B15744.9;38957 B15744.10;35946 B15744.11;40053 B15744.12;40931 B15744.13;44341 B15744.14;44371 B15744.15;44601 B15744.16;29834 B15744.17;40997 B15744.18;41021 B15744.19;45311 B15744.20;36179 B15744.21;42152 B15744.22;45640 B15744.23;46201 B15744.24;36195 B15744.25;45652 B15744.26;42177 B15744.27;46246 B15744.28;42246 B15744.29;46479 B15744.30;46497 B15744.31;46551 B15744.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13472 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1137863) 67108864, degreeTerms% "13472 1;13475 -1;26196 -1;29349 -1;31465 -1;34029 -1;29772 -1;35910 -1;38998 -1;40007 -1;37086 -1;39450 -1;39487 -1;40636 -1;40931 -1;44341 -1;44371 -1;44601 -1;33415 -1;41229 -1;45151 -1;45409 -1;36179 -1;42152 -1;45640 -1;46201 -1;41912 -1;46374 -1;46392 -1;46428 -1;42246 -1;46479 -1;46497 -1;46551 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13475 B15744.0;26196 B15744.33;29349 B15744.34;31465 B15744.35;34029 B15744.36;29772 B15744.5;35910 B15744.6;38998 B15744.7;40007 B15744.8;37086 B15744.37;39450 B15744.38;39487 B15744.39;40636 B15744.40;40931 B15744.13;44341 B15744.14;44371 B15744.15;44601 B15744.16;33415 B15744.41;41229 B15744.42;45151 B15744.43;45409 B15744.44;36179 B15744.21;42152 B15744.22;45640 B15744.23;46201 B15744.24;41912 B15744.45;46374 B15744.46;46392 B15744.47;46428 B15744.48;42246 B15744.29;46479 B15744.30;46497 B15744.31;46551 B15744.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13472 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (23143) 33554432, degreeTerms% "13472 1;13474 -1;26212 -1;31419 -1;29408 -1;34078 -1;29783 -1;38957 -1;35946 -1;40053 -1;37086 -1;39450 -1;39487 -1;40636 -1;40931 -1;44341 -1;44371 -1;44601 -1;33423 -1;45153 -1;41256 -1;45445 -1;36195 -1;45652 -1;42177 -1;46246 -1;41912 -1;46374 -1;46392 -1;46428 -1;42246 -1;46479 -1;46497 -1;46551 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13474 B15744.0;26212 B15744.49;31419 B15744.50;29408 B15744.51;34078 B15744.52;29783 B15744.9;38957 B15744.10;35946 B15744.11;40053 B15744.12;37086 B15744.37;39450 B15744.38;39487 B15744.39;40636 B15744.40;40931 B15744.13;44341 B15744.14;44371 B15744.15;44601 B15744.16;33423 B15744.53;45153 B15744.54;41256 B15744.55;45445 B15744.56;36195 B15744.25;45652 B15744.26;42177 B15744.27;46246 B15744.28;41912 B15744.45;46374 B15744.46;46392 B15744.47;46428 B15744.48;42246 B15744.29;46479 B15744.30;46497 B15744.31;46551 B15744.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13472 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (93161) 33554432, degreeTerms% "13472 1;13473 -1;26988 -1;38288 -1;38328 -1;44894 -1;29834 -1;40997 -1;41021 -1;45311 -1;33415 -1;41229 -1;45151 -1;45409 -1;36179 -1;42152 -1;45640 -1;46201 -1;33423 -1;45153 -1;41256 -1;45445 -1;36195 -1;45652 -1;42177 -1;46246 -1;41912 -1;46374 -1;46392 -1;46428 -1;42246 -1;46479 -1;46497 -1;46551 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13473 B15744.0;26988 B15744.57;38288 B15744.58;38328 B15744.59;44894 B15744.60;29834 B15744.17;40997 B15744.18;41021 B15744.19;45311 B15744.20;33415 B15744.41;41229 B15744.42;45151 B15744.43;45409 B15744.44;36179 B15744.21;42152 B15744.22;45640 B15744.23;46201 B15744.24;33423 B15744.53;45153 B15744.54;41256 B15744.55;45445 B15744.56;36195 B15744.25;45652 B15744.26;42177 B15744.27;46246 B15744.28;41912 B15744.45;46374 B15744.46;46392 B15744.47;46428 B15744.48;42246 B15744.29;46479 B15744.30;46497 B15744.31;46551 B15744.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13479 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-154969) 33554432, degreeTerms% "13479 1;13483 -1;22959 -1;23959 -1;29141 -1;33936 -1;29355 -1;34031 -2;35913 -1;40008 -2;31424 -1;38958 -1;39452 -1;40637 -1;44342 -1;44602 -1;38304 -1;44907 -1;40994 -1;45312 -1;41232 -1;45415 -2;42147 -1;46205 -2;45153 -1;45636 -1;46374 -1;46429 -1;46474 -1;46552 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13483 B15744.61;22959 B15744.62;23959 B15744.63;29141 B15744.2;33936 B15744.4;29355 B15744.34;34031 B15744.36;35913 B15744.6;40008 B15744.8;31424 B15744.50;34031 B15744.52;38958 B15744.10;40008 B15744.12;39452 B15744.38;40637 B15744.40;44342 B15744.14;44602 B15744.16;38304 B15744.58;44907 B15744.60;40994 B15744.18;45312 B15744.20;41232 B15744.42;45415 B15744.44;42147 B15744.22;46205 B15744.24;45153 B15744.64;45415 B15744.65;45636 B15744.26;46205 B15744.28;46374 B15744.66;46429 B15744.48;46474 B15744.30;46552 B15744.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13479 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-154969) 33554432, degreeTerms% "13479 1;13483 -1;22959 -1;23959 -1;29141 -1;33936 -1;31424 -1;34031 -2;38958 -1;40008 -2;29355 -1;35913 -1;39452 -1;40637 -1;44342 -1;44602 -1;38304 -1;44907 -1;40994 -1;45312 -1;45153 -1;45415 -2;45636 -1;46205 -2;41232 -1;42147 -1;46374 -1;46429 -1;46474 -1;46552 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13483 B15744.61;22959 B15744.62;23959 B15744.63;29141 B15744.2;33936 B15744.4;29355 B15744.34;34031 B15744.36;35913 B15744.6;40008 B15744.8;31424 B15744.50;34031 B15744.52;38958 B15744.10;40008 B15744.12;39452 B15744.38;40637 B15744.40;44342 B15744.14;44602 B15744.16;38304 B15744.58;44907 B15744.60;40994 B15744.18;45312 B15744.20;41232 B15744.42;45415 B15744.44;42147 B15744.22;46205 B15744.24;45153 B15744.64;45415 B15744.65;45636 B15744.26;46205 B15744.28;46374 B15744.66;46429 B15744.48;46474 B15744.30;46552 B15744.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13479 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-30785) 2097152, degreeTerms% "13479 1;13482 -1;25696 -1;29141 -2;33936 -1;29766 -2;35913 -2;38958 -2;40008 -2;40924 -1;44342 -2;44602 -1;29832 -1;40994 -2;45312 -1;36176 -2;42147 -2;45636 -2;46205 -2;42244 -1;46474 -2;46552 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13482 B15744.0;25696 B15744.1;29141 B15744.2;29141 B15744.3;33936 B15744.4;29766 B15744.5;35913 B15744.6;38958 B15744.7;40008 B15744.8;29766 B15744.9;38958 B15744.10;35913 B15744.11;40008 B15744.12;40924 B15744.13;44342 B15744.14;44342 B15744.15;44602 B15744.16;29832 B15744.17;40994 B15744.18;40994 B15744.19;45312 B15744.20;36176 B15744.21;42147 B15744.22;45636 B15744.23;46205 B15744.24;36176 B15744.25;45636 B15744.26;42147 B15744.27;46205 B15744.28;42244 B15744.29;46474 B15744.30;46474 B15744.31;46552 B15744.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13479 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (59667) 33554432, degreeTerms% "13479 1;13481 -1;26198 -1;29355 -1;31424 -1;34031 -1;29766 -1;35913 -1;38958 -1;40008 -1;37087 -1;39452 -2;40637 -1;40924 -1;44342 -2;44602 -1;33432 -1;41232 -1;45153 -1;45415 -1;36176 -1;42147 -1;45636 -1;46205 -1;41920 -1;46374 -2;46429 -1;42244 -1;46474 -2;46552 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13481 B15744.61;26198 B15744.33;29355 B15744.34;31424 B15744.35;34031 B15744.36;29766 B15744.5;35913 B15744.6;38958 B15744.7;40008 B15744.8;37087 B15744.37;39452 B15744.38;39452 B15744.39;40637 B15744.40;40924 B15744.13;44342 B15744.14;44342 B15744.15;44602 B15744.16;33432 B15744.41;41232 B15744.42;45153 B15744.43;45415 B15744.44;36176 B15744.21;42147 B15744.22;45636 B15744.23;46205 B15744.24;41920 B15744.67;46374 B15744.66;46374 B15744.47;46429 B15744.48;42244 B15744.29;46474 B15744.30;46474 B15744.31;46552 B15744.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13479 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (59667) 33554432, degreeTerms% "13479 1;13481 -1;26198 -1;31424 -1;29355 -1;34031 -1;29766 -1;38958 -1;35913 -1;40008 -1;37087 -1;39452 -2;40637 -1;40924 -1;44342 -2;44602 -1;33432 -1;45153 -1;41232 -1;45415 -1;36176 -1;45636 -1;42147 -1;46205 -1;41920 -1;46374 -2;46429 -1;42244 -1;46474 -2;46552 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13481 B15744.61;26198 B15744.33;29355 B15744.34;31424 B15744.35;34031 B15744.36;29766 B15744.5;35913 B15744.6;38958 B15744.7;40008 B15744.8;37087 B15744.37;39452 B15744.38;39452 B15744.39;40637 B15744.40;40924 B15744.13;44342 B15744.14;44342 B15744.15;44602 B15744.16;33432 B15744.41;41232 B15744.42;45153 B15744.43;45415 B15744.44;36176 B15744.21;42147 B15744.22;45636 B15744.23;46205 B15744.24;41920 B15744.67;46374 B15744.66;46374 B15744.47;46429 B15744.48;42244 B15744.29;46474 B15744.30;46474 B15744.31;46552 B15744.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13479 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-338401) 16777216, degreeTerms% "13479 1;13480 -1;27006 -1;38304 -2;44907 -1;29832 -1;40994 -2;45312 -1;33432 -2;41232 -2;45153 -2;45415 -2;36176 -2;42147 -2;45636 -2;46205 -2;41920 -1;46374 -2;46429 -1;42244 -1;46474 -2;46552 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13480 B15744.0;27006 B15744.57;38304 B15744.58;38304 B15744.59;44907 B15744.60;29832 B15744.17;40994 B15744.18;40994 B15744.19;45312 B15744.20;33432 B15744.41;41232 B15744.42;45153 B15744.43;45415 B15744.44;36176 B15744.21;42147 B15744.22;45636 B15744.23;46205 B15744.24;33432 B15744.53;45153 B15744.64;41232 B15744.55;45415 B15744.65;36176 B15744.25;45636 B15744.26;42147 B15744.27;46205 B15744.28;41920 B15744.67;46374 B15744.66;46374 B15744.47;46429 B15744.48;42244 B15744.29;46474 B15744.30;46474 B15744.31;46552 B15744.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13484 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-151911) 16777216, degreeTerms% "13484 1;13490 -1;22960 -1;23960 -1;29145 -1;33937 -1;29351 -1;34030 -1;35915 -1;40009 -1;31425 -1;34042 -1;38959 -1;40031 -1;39451 -1;40629 -1;44343 -1;44604 -1;38306 -1;44908 -1;41002 -1;45313 -1;41201 -1;45412 -1;42150 -1;46208 -1;45163 -1;45424 -1;45651 -1;46219 -1;46377 -1;46430 -1;46477 -1;46553 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13490 B15744.0;22960 B15744.62;23960 B15744.63;29145 B15744.2;33937 B15744.4;29351 B15744.34;34030 B15744.36;35915 B15744.6;40009 B15744.8;31425 B15744.50;34042 B15744.52;38959 B15744.10;40031 B15744.12;39451 B15744.38;40629 B15744.68;44343 B15744.14;44604 B15744.16;38306 B15744.58;44908 B15744.60;41002 B15744.18;45313 B15744.20;41201 B15744.42;45412 B15744.44;42150 B15744.22;46208 B15744.24;45163 B15744.64;45424 B15744.56;45651 B15744.26;46219 B15744.69;46377 B15744.66;46430 B15744.48;46477 B15744.30;46553 B15744.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13484 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-257355) 16777216, degreeTerms% "13484 1;13489 -1;22968 -1;23960 -1;29151 -1;33937 -1;31414 -1;34030 -1;38969 -1;40009 -1;29365 -1;34042 -1;35929 -1;40031 -1;39441 -1;40629 -1;44352 -1;44604 -1;38313 -1;44908 -1;41019 -1;45313 -1;45137 -1;45412 -1;45638 -1;46208 -1;41250 -1;45424 -1;42175 -1;46219 -1;46384 -1;46430 -1;46498 -1;46553 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13489 B15744.0;22968 B15744.70;23960 B15744.63;29151 B15744.3;33937 B15744.4;31414 B15744.35;34030 B15744.36;38969 B15744.7;40009 B15744.8;29365 B15744.51;34042 B15744.52;35929 B15744.11;40031 B15744.12;39441 B15744.39;40629 B15744.68;44352 B15744.15;44604 B15744.16;38313 B15744.59;44908 B15744.60;41019 B15744.19;45313 B15744.20;45137 B15744.71;45412 B15744.44;45638 B15744.23;46208 B15744.24;41250 B15744.55;45424 B15744.56;42175 B15744.27;46219 B15744.69;46384 B15744.72;46430 B15744.48;46498 B15744.31;46553 B15744.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13484 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2198963) 67108864, degreeTerms% "13484 1;13488 -1;25702 -1;29145 -1;29151 -1;33937 -1;29769 -1;35915 -1;38969 -1;40009 -1;29782 -1;38959 -1;35929 -1;40031 -1;40927 -1;44343 -1;44352 -1;44604 -1;29838 -1;41002 -1;41019 -1;45313 -1;36178 -1;42150 -1;45638 -1;46208 -1;36197 -1;45651 -1;42175 -1;46219 -1;42250 -1;46477 -1;46498 -1;46553 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13488 B15744.0;25702 B15744.1;29145 B15744.2;29151 B15744.3;33937 B15744.4;29769 B15744.5;35915 B15744.6;38969 B15744.7;40009 B15744.8;29782 B15744.9;38959 B15744.10;35929 B15744.11;40031 B15744.12;40927 B15744.13;44343 B15744.14;44352 B15744.15;44604 B15744.16;29838 B15744.17;41002 B15744.18;41019 B15744.19;45313 B15744.20;36178 B15744.21;42150 B15744.22;45638 B15744.23;46208 B15744.24;36197 B15744.25;45651 B15744.26;42175 B15744.27;46219 B15744.69;42250 B15744.29;46477 B15744.30;46498 B15744.31;46553 B15744.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13484 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-7627) 16777216, degreeTerms% "13484 1;13487 -1;26174 -1;29351 -1;31414 -1;34030 -1;29769 -1;35915 -1;38969 -1;40009 -1;37067 -1;39451 -1;39441 -1;40629 -1;40927 -1;44343 -1;44352 -1;44604 -1;33400 -1;41201 -1;45137 -1;45412 -1;36178 -1;42150 -1;45638 -1;46208 -1;41922 -1;46377 -1;46384 -1;46430 -1;42250 -1;46477 -1;46498 -1;46553 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13487 B15744.0;26174 B15744.33;29351 B15744.34;31414 B15744.35;34030 B15744.36;29769 B15744.5;35915 B15744.6;38969 B15744.7;40009 B15744.8;37067 B15744.37;39451 B15744.38;39441 B15744.39;40629 B15744.68;40927 B15744.13;44343 B15744.14;44352 B15744.15;44604 B15744.16;33400 B15744.41;41201 B15744.42;45137 B15744.71;45412 B15744.44;36178 B15744.21;42150 B15744.22;45638 B15744.23;46208 B15744.24;41922 B15744.67;46377 B15744.66;46384 B15744.72;46430 B15744.48;42250 B15744.29;46477 B15744.30;46498 B15744.31;46553 B15744.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13484 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1121237) 67108864, degreeTerms% "13484 1;13486 -1;26207 -1;31425 -1;29365 -1;34042 -1;29782 -1;38959 -1;35929 -1;40031 -1;37067 -1;39451 -1;39441 -1;40629 -1;40927 -1;44343 -1;44352 -1;44604 -1;33438 -1;45163 -1;41250 -1;45424 -1;36197 -1;45651 -1;42175 -1;46219 -1;41922 -1;46377 -1;46384 -1;46430 -1;42250 -1;46477 -1;46498 -1;46553 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13486 B15744.0;26207 B15744.49;31425 B15744.50;29365 B15744.51;34042 B15744.52;29782 B15744.9;38959 B15744.10;35929 B15744.11;40031 B15744.12;37067 B15744.37;39451 B15744.38;39441 B15744.39;40629 B15744.68;40927 B15744.13;44343 B15744.14;44352 B15744.15;44604 B15744.16;33438 B15744.53;45163 B15744.64;41250 B15744.55;45424 B15744.56;36197 B15744.25;45651 B15744.26;42175 B15744.27;46219 B15744.69;41922 B15744.67;46377 B15744.66;46384 B15744.72;46430 B15744.48;42250 B15744.29;46477 B15744.30;46498 B15744.31;46553 B15744.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13484 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (48303) 8388608, degreeTerms% "13484 1;13485 -1;27008 -1;38306 -1;38313 -1;44908 -1;29838 -1;41002 -1;41019 -1;45313 -1;33400 -1;41201 -1;45137 -1;45412 -1;36178 -1;42150 -1;45638 -1;46208 -1;33438 -1;45163 -1;41250 -1;45424 -1;36197 -1;45651 -1;42175 -1;46219 -1;41922 -1;46377 -1;46384 -1;46430 -1;42250 -1;46477 -1;46498 -1;46553 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13485 B15744.0;27008 B15744.57;38306 B15744.58;38313 B15744.59;44908 B15744.60;29838 B15744.17;41002 B15744.18;41019 B15744.19;45313 B15744.20;33400 B15744.41;41201 B15744.42;45137 B15744.71;45412 B15744.44;36178 B15744.21;42150 B15744.22;45638 B15744.23;46208 B15744.24;33438 B15744.53;45163 B15744.64;41250 B15744.55;45424 B15744.56;36197 B15744.25;45651 B15744.26;42175 B15744.27;46219 B15744.69;41922 B15744.67;46377 B15744.66;46384 B15744.72;46430 B15744.48;42250 B15744.29;46477 B15744.30;46498 B15744.31;46553 B15744.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15744
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15760

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13491 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-329977) 67108864, degreeTerms% "13491 1;13497 -1;22961 -1;23961 -1;29146 -1;33939 -1;29356 -1;34033 -1;35917 -1;40011 -1;31426 -1;34061 -1;38960 -1;40041 -1;39453 -1;40639 -1;44344 -1;44605 -1;38301 -1;44898 -1;41000 -1;45314 -1;41234 -1;45418 -1;42156 -1;46212 -1;45160 -1;45426 -1;45650 -1;46217 -1;46378 -1;46431 -1;46480 -1;46554 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13497 B15744.0;22961 B15744.62;23961 B15744.63;29146 B15744.2;33939 B15744.4;29356 B15744.34;34033 B15744.36;35917 B15744.6;40011 B15744.8;31426 B15744.50;34061 B15744.52;38960 B15744.10;40041 B15744.12;39453 B15744.38;40639 B15744.40;44344 B15744.14;44605 B15744.16;38301 B15744.58;44898 B15744.73;41000 B15744.18;45314 B15744.20;41234 B15744.42;45418 B15744.44;42156 B15744.22;46212 B15744.24;45160 B15744.64;45426 B15744.65;45650 B15744.26;46217 B15744.28;46378 B15744.66;46431 B15744.48;46480 B15744.30;46554 B15744.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13491 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-262883) 33554432, degreeTerms% "13491 1;13496 -1;22976 -1;23961 -1;29160 -1;33939 -1;31433 -1;34033 -1;38988 -1;40011 -1;29374 -1;34061 -1;35921 -1;40041 -1;39471 -1;40639 -1;44362 -1;44605 -1;38294 -1;44898 -1;41018 -1;45314 -1;45155 -1;45418 -1;45642 -1;46212 -1;41239 -1;45426 -1;42173 -1;46217 -1;46391 -1;46431 -1;46496 -1;46554 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13496 B15744.0;22976 B15744.70;23961 B15744.63;29160 B15744.3;33939 B15744.4;31433 B15744.35;34033 B15744.36;38988 B15744.7;40011 B15744.8;29374 B15744.51;34061 B15744.52;35921 B15744.11;40041 B15744.12;39471 B15744.39;40639 B15744.40;44362 B15744.15;44605 B15744.16;38294 B15744.59;44898 B15744.73;41018 B15744.19;45314 B15744.20;45155 B15744.43;45418 B15744.44;45642 B15744.23;46212 B15744.24;41239 B15744.55;45426 B15744.65;42173 B15744.27;46217 B15744.28;46391 B15744.47;46431 B15744.48;46496 B15744.31;46554 B15744.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13491 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1498159) 33554432, degreeTerms% "13491 1;13495 -1;25703 -1;29146 -1;29160 -1;33939 -1;29774 -1;35917 -1;38988 -1;40011 -1;29781 -1;38960 -1;35921 -1;40041 -1;40932 -1;44344 -1;44362 -1;44605 -1;29835 -1;41000 -1;41018 -1;45314 -1;36180 -1;42156 -1;45642 -1;46212 -1;36194 -1;45650 -1;42173 -1;46217 -1;42247 -1;46480 -1;46496 -1;46554 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13495 B15744.0;25703 B15744.1;29146 B15744.2;29160 B15744.3;33939 B15744.4;29774 B15744.5;35917 B15744.6;38988 B15744.7;40011 B15744.8;29781 B15744.9;38960 B15744.10;35921 B15744.11;40041 B15744.12;40932 B15744.13;44344 B15744.14;44362 B15744.15;44605 B15744.16;29835 B15744.17;41000 B15744.18;41018 B15744.19;45314 B15744.20;36180 B15744.21;42156 B15744.22;45642 B15744.23;46212 B15744.24;36194 B15744.25;45650 B15744.26;42173 B15744.27;46217 B15744.28;42247 B15744.29;46480 B15744.30;46496 B15744.31;46554 B15744.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13491 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1265981) 67108864, degreeTerms% "13491 1;13494 -1;26200 -1;29356 -1;31433 -1;34033 -1;29774 -1;35917 -1;38988 -1;40011 -1;37088 -1;39453 -1;39471 -1;40639 -1;40932 -1;44344 -1;44362 -1;44605 -1;33421 -1;41234 -1;45155 -1;45418 -1;36180 -1;42156 -1;45642 -1;46212 -1;41913 -1;46378 -1;46391 -1;46431 -1;42247 -1;46480 -1;46496 -1;46554 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13494 B15744.0;26200 B15744.33;29356 B15744.34;31433 B15744.35;34033 B15744.36;29774 B15744.5;35917 B15744.6;38988 B15744.7;40011 B15744.8;37088 B15744.37;39453 B15744.38;39471 B15744.39;40639 B15744.40;40932 B15744.13;44344 B15744.14;44362 B15744.15;44605 B15744.16;33421 B15744.41;41234 B15744.42;45155 B15744.43;45418 B15744.44;36180 B15744.21;42156 B15744.22;45642 B15744.23;46212 B15744.24;41913 B15744.74;46378 B15744.66;46391 B15744.47;46431 B15744.48;42247 B15744.29;46480 B15744.30;46496 B15744.31;46554 B15744.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13491 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1115175) 67108864, degreeTerms% "13491 1;13493 -1;26203 -1;31426 -1;29374 -1;34061 -1;29781 -1;38960 -1;35921 -1;40041 -1;37088 -1;39453 -1;39471 -1;40639 -1;40932 -1;44344 -1;44362 -1;44605 -1;33417 -1;45160 -1;41239 -1;45426 -1;36194 -1;45650 -1;42173 -1;46217 -1;41913 -1;46378 -1;46391 -1;46431 -1;42247 -1;46480 -1;46496 -1;46554 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13493 B15744.0;26203 B15744.49;31426 B15744.50;29374 B15744.51;34061 B15744.52;29781 B15744.9;38960 B15744.10;35921 B15744.11;40041 B15744.12;37088 B15744.37;39453 B15744.38;39471 B15744.39;40639 B15744.40;40932 B15744.13;44344 B15744.14;44362 B15744.15;44605 B15744.16;33417 B15744.53;45160 B15744.64;41239 B15744.55;45426 B15744.65;36194 B15744.25;45650 B15744.26;42173 B15744.27;46217 B15744.28;41913 B15744.74;46378 B15744.66;46391 B15744.47;46431 B15744.48;42247 B15744.29;46480 B15744.30;46496 B15744.31;46554 B15744.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13491 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (552019) 67108864, degreeTerms% "13491 1;13492 -1;26989 -1;38301 -1;38294 -1;44898 -1;29835 -1;41000 -1;41018 -1;45314 -1;33421 -1;41234 -1;45155 -1;45418 -1;36180 -1;42156 -1;45642 -1;46212 -1;33417 -1;45160 -1;41239 -1;45426 -1;36194 -1;45650 -1;42173 -1;46217 -1;41913 -1;46378 -1;46391 -1;46431 -1;42247 -1;46480 -1;46496 -1;46554 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13492 B15744.0;26989 B15744.75;38301 B15744.58;38294 B15744.59;44898 B15744.73;29835 B15744.17;41000 B15744.18;41018 B15744.19;45314 B15744.20;33421 B15744.41;41234 B15744.42;45155 B15744.43;45418 B15744.44;36180 B15744.21;42156 B15744.22;45642 B15744.23;46212 B15744.24;33417 B15744.53;45160 B15744.64;41239 B15744.55;45426 B15744.65;36194 B15744.25;45650 B15744.26;42173 B15744.27;46217 B15744.28;41913 B15744.74;46378 B15744.66;46391 B15744.47;46431 B15744.48;42247 B15744.29;46480 B15744.30;46496 B15744.31;46554 B15744.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13498 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1264051) 67108864, degreeTerms% "13498 1;13504 -1;22962 -1;23962 -1;29142 -1;33940 -1;29352 -1;34034 -1;35912 -1;40012 -1;31427 -1;34082 -1;38962 -1;40056 -1;39455 -1;40641 -1;44345 -1;44607 -1;38303 -1;44910 -1;40993 -1;45317 -1;41190 -1;45411 -1;42133 -1;46203 -1;45168 -1;45449 -1;45646 -1;46241 -1;46365 -1;46432 -1;46453 -1;46555 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13504 B15744.0;22962 B15744.62;23962 B15744.63;29142 B15744.2;33940 B15744.4;29352 B15744.34;34034 B15744.36;35912 B15744.6;40012 B15744.8;31427 B15744.50;34082 B15744.52;38962 B15744.10;40056 B15744.12;39455 B15744.38;40641 B15744.40;44345 B15744.14;44607 B15744.16;38303 B15744.58;44910 B15744.60;40993 B15744.18;45317 B15744.20;41190 B15744.42;45411 B15744.44;42133 B15744.22;46203 B15744.24;45168 B15744.64;45449 B15744.56;45646 B15744.26;46241 B15744.28;46365 B15744.66;46432 B15744.48;46453 B15744.30;46555 B15744.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13498 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-119511) 4194304, degreeTerms% "13498 1;13503 -1;22993 -1;23962 -1;29177 -1;33940 -1;31448 -1;34034 -1;38999 -1;40012 -1;29409 -1;34082 -1;35943 -1;40056 -1;39491 -1;40641 -1;44373 -1;44607 -1;38344 -1;44910 -1;41016 -1;45317 -1;45132 -1;45411 -1;45626 -1;46203 -1;41255 -1;45449 -1;42169 -1;46241 -1;46380 -1;46432 -1;46484 -1;46555 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13503 B15744.0;22993 B15744.70;23962 B15744.63;29177 B15744.3;33940 B15744.4;31448 B15744.35;34034 B15744.36;38999 B15744.7;40012 B15744.8;29409 B15744.51;34082 B15744.52;35943 B15744.11;40056 B15744.12;39491 B15744.39;40641 B15744.40;44373 B15744.15;44607 B15744.16;38344 B15744.59;44910 B15744.60;41016 B15744.19;45317 B15744.20;45132 B15744.43;45411 B15744.44;45626 B15744.23;46203 B15744.24;41255 B15744.55;45449 B15744.56;42169 B15744.27;46241 B15744.28;46380 B15744.47;46432 B15744.48;46484 B15744.31;46555 B15744.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13498 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (1816207) 67108864, degreeTerms% "13498 1;13502 -1;25697 -1;29142 -1;29177 -1;33940 -1;29755 -1;35912 -1;38999 -1;40012 -1;29776 -1;38962 -1;35943 -1;40056 -1;40913 -1;44345 -1;44373 -1;44607 -1;29822 -1;40993 -1;41016 -1;45317 -1;36166 -1;42133 -1;45626 -1;46203 -1;36183 -1;45646 -1;42169 -1;46241 -1;42226 -1;46453 -1;46484 -1;46555 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13502 B15744.0;25697 B15744.1;29142 B15744.2;29177 B15744.3;33940 B15744.4;29755 B15744.5;35912 B15744.6;38999 B15744.7;40012 B15744.8;29776 B15744.9;38962 B15744.10;35943 B15744.11;40056 B15744.12;40913 B15744.13;44345 B15744.14;44373 B15744.15;44607 B15744.16;29822 B15744.17;40993 B15744.18;41016 B15744.19;45317 B15744.20;36166 B15744.21;42133 B15744.22;45626 B15744.23;46203 B15744.24;36183 B15744.25;45646 B15744.26;42169 B15744.27;46241 B15744.28;42226 B15744.29;46453 B15744.30;46484 B15744.31;46555 B15744.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13498 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (349433) 33554432, degreeTerms% "13498 1;13501 -1;26165 -1;29352 -1;31448 -1;34034 -1;29755 -1;35912 -1;38999 -1;40012 -1;37075 -1;39455 -1;39491 -1;40641 -1;40913 -1;44345 -1;44373 -1;44607 -1;33381 -1;41190 -1;45132 -1;45411 -1;36166 -1;42133 -1;45626 -1;46203 -1;41916 -1;46365 -1;46380 -1;46432 -1;42226 -1;46453 -1;46484 -1;46555 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13501 B15744.0;26165 B15744.33;29352 B15744.34;31448 B15744.35;34034 B15744.36;29755 B15744.5;35912 B15744.6;38999 B15744.7;40012 B15744.8;37075 B15744.37;39455 B15744.38;39491 B15744.39;40641 B15744.40;40913 B15744.13;44345 B15744.14;44373 B15744.15;44607 B15744.16;33381 B15744.41;41190 B15744.42;45132 B15744.43;45411 B15744.44;36166 B15744.21;42133 B15744.22;45626 B15744.23;46203 B15744.24;41916 B15744.67;46365 B15744.66;46380 B15744.47;46432 B15744.48;42226 B15744.29;46453 B15744.30;46484 B15744.31;46555 B15744.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13498 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-615281) 67108864, degreeTerms% "13498 1;13500 -1;26211 -1;31427 -1;29409 -1;34082 -1;29776 -1;38962 -1;35943 -1;40056 -1;37075 -1;39455 -1;39491 -1;40641 -1;40913 -1;44345 -1;44373 -1;44607 -1;33435 -1;45168 -1;41255 -1;45449 -1;36183 -1;45646 -1;42169 -1;46241 -1;41916 -1;46365 -1;46380 -1;46432 -1;42226 -1;46453 -1;46484 -1;46555 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13500 B15744.0;26211 B15744.49;31427 B15744.50;29409 B15744.51;34082 B15744.52;29776 B15744.9;38962 B15744.10;35943 B15744.11;40056 B15744.12;37075 B15744.37;39455 B15744.38;39491 B15744.39;40641 B15744.40;40913 B15744.13;44345 B15744.14;44373 B15744.15;44607 B15744.16;33435 B15744.53;45168 B15744.64;41255 B15744.55;45449 B15744.56;36183 B15744.25;45646 B15744.26;42169 B15744.27;46241 B15744.28;41916 B15744.67;46365 B15744.66;46380 B15744.47;46432 B15744.48;42226 B15744.29;46453 B15744.30;46484 B15744.31;46555 B15744.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13498 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (11059) 1048576, degreeTerms% "13498 1;13499 -1;27000 -1;38303 -1;38344 -1;44910 -1;29822 -1;40993 -1;41016 -1;45317 -1;33381 -1;41190 -1;45132 -1;45411 -1;36166 -1;42133 -1;45626 -1;46203 -1;33435 -1;45168 -1;41255 -1;45449 -1;36183 -1;45646 -1;42169 -1;46241 -1;41916 -1;46365 -1;46380 -1;46432 -1;42226 -1;46453 -1;46484 -1;46555 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13499 B15744.0;27000 B15744.57;38303 B15744.58;38344 B15744.59;44910 B15744.60;29822 B15744.17;40993 B15744.18;41016 B15744.19;45317 B15744.20;33381 B15744.41;41190 B15744.42;45132 B15744.43;45411 B15744.44;36166 B15744.21;42133 B15744.22;45626 B15744.23;46203 B15744.24;33435 B15744.53;45168 B15744.64;41255 B15744.55;45449 B15744.56;36183 B15744.25;45646 B15744.26;42169 B15744.27;46241 B15744.28;41916 B15744.67;46365 B15744.66;46380 B15744.47;46432 B15744.48;42226 B15744.29;46453 B15744.30;46484 B15744.31;46555 B15744.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13505 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-24401) 4194304, degreeTerms% "13505 1;13511 -1;22963 -1;23963 -1;29143 -1;33941 -1;29357 -1;34037 -1;35914 -1;40014 -1;31421 -1;34079 -1;38961 -1;40054 -1;39457 -1;40643 -1;44346 -1;44608 -1;38305 -1;44911 -1;40995 -1;45318 -1;41233 -1;45416 -1;42148 -1;46206 -1;45135 -1;45435 -1;45627 -1;46227 -1;46373 -1;46433 -1;46473 -1;46556 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13511 B15744.0;22963 B15744.62;23963 B15744.63;29143 B15744.2;33941 B15744.4;29357 B15744.34;34037 B15744.36;35914 B15744.6;40014 B15744.8;31421 B15744.50;34079 B15744.52;38961 B15744.10;40054 B15744.12;39457 B15744.38;40643 B15744.40;44346 B15744.14;44608 B15744.16;38305 B15744.58;44911 B15744.60;40995 B15744.18;45318 B15744.20;41233 B15744.42;45416 B15744.44;42148 B15744.22;46206 B15744.24;45135 B15744.64;45435 B15744.65;45627 B15744.26;46227 B15744.28;46373 B15744.66;46433 B15744.48;46473 B15744.30;46556 B15744.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13505 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (180025) 16777216, degreeTerms% "13505 1;13510 -1;22992 -1;23963 -1;29176 -1;33941 -1;31466 -1;34037 -1;39000 -1;40014 -1;29395 -1;34079 -1;35937 -1;40054 -1;39489 -1;40643 -1;44372 -1;44608 -1;38339 -1;44911 -1;41005 -1;45318 -1;45154 -1;45416 -1;45637 -1;46206 -1;41194 -1;45435 -1;42135 -1;46227 -1;46367 -1;46433 -1;46455 -1;46556 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13510 B15744.0;22992 B15744.70;23963 B15744.63;29176 B15744.3;33941 B15744.4;31466 B15744.35;34037 B15744.36;39000 B15744.7;40014 B15744.8;29395 B15744.51;34079 B15744.52;35937 B15744.11;40054 B15744.12;39489 B15744.39;40643 B15744.40;44372 B15744.15;44608 B15744.16;38339 B15744.59;44911 B15744.60;41005 B15744.19;45318 B15744.20;45154 B15744.43;45416 B15744.44;45637 B15744.23;46206 B15744.24;41194 B15744.55;45435 B15744.65;42135 B15744.27;46227 B15744.28;46367 B15744.47;46433 B15744.48;46455 B15744.31;46556 B15744.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13505 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (483215) 67108864, degreeTerms% "13505 1;13509 -1;25698 -1;29143 -1;29176 -1;33941 -1;29767 -1;35914 -1;39000 -1;40014 -1;29756 -1;38961 -1;35937 -1;40054 -1;40914 -1;44346 -1;44372 -1;44608 -1;29823 -1;40995 -1;41005 -1;45318 -1;36175 -1;42148 -1;45637 -1;46206 -1;36168 -1;45627 -1;42135 -1;46227 -1;42227 -1;46473 -1;46455 -1;46556 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13509 B15744.0;25698 B15744.1;29143 B15744.2;29176 B15744.3;33941 B15744.4;29767 B15744.5;35914 B15744.6;39000 B15744.7;40014 B15744.8;29756 B15744.9;38961 B15744.10;35937 B15744.11;40054 B15744.12;40914 B15744.76;44346 B15744.14;44372 B15744.15;44608 B15744.16;29823 B15744.77;40995 B15744.18;41005 B15744.19;45318 B15744.20;36175 B15744.21;42148 B15744.22;45637 B15744.23;46206 B15744.24;36168 B15744.25;45627 B15744.26;42135 B15744.27;46227 B15744.28;42227 B15744.78;46473 B15744.30;46455 B15744.31;46556 B15744.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13505 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (573775) 67108864, degreeTerms% "13505 1;13508 -1;26199 -1;29357 -1;31466 -1;34037 -1;29767 -1;35914 -1;39000 -1;40014 -1;37077 -1;39457 -1;39489 -1;40643 -1;40914 -1;44346 -1;44372 -1;44608 -1;33431 -1;41233 -1;45154 -1;45416 -1;36175 -1;42148 -1;45637 -1;46206 -1;41917 -1;46373 -1;46367 -1;46433 -1;42227 -1;46473 -1;46455 -1;46556 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13508 B15744.0;26199 B15744.33;29357 B15744.34;31466 B15744.35;34037 B15744.36;29767 B15744.5;35914 B15744.6;39000 B15744.7;40014 B15744.8;37077 B15744.79;39457 B15744.38;39489 B15744.39;40643 B15744.40;40914 B15744.76;44346 B15744.14;44372 B15744.15;44608 B15744.16;33431 B15744.41;41233 B15744.42;45154 B15744.43;45416 B15744.44;36175 B15744.21;42148 B15744.22;45637 B15744.23;46206 B15744.24;41917 B15744.80;46373 B15744.66;46367 B15744.47;46433 B15744.48;42227 B15744.78;46473 B15744.30;46455 B15744.31;46556 B15744.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15760
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15776

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13505 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (67447) 67108864, degreeTerms% "13505 1;13507 -1;26168 -1;31421 -1;29395 -1;34079 -1;29756 -1;38961 -1;35937 -1;40054 -1;37077 -1;39457 -1;39489 -1;40643 -1;40914 -1;44346 -1;44372 -1;44608 -1;33383 -1;45135 -1;41194 -1;45435 -1;36168 -1;45627 -1;42135 -1;46227 -1;41917 -1;46373 -1;46367 -1;46433 -1;42227 -1;46473 -1;46455 -1;46556 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13507 B15744.0;26168 B15744.49;31421 B15744.50;29395 B15744.51;34079 B15744.52;29756 B15744.9;38961 B15744.10;35937 B15744.11;40054 B15744.12;37077 B15744.79;39457 B15744.38;39489 B15744.39;40643 B15744.40;40914 B15744.76;44346 B15744.14;44372 B15744.15;44608 B15744.16;33383 B15744.53;45135 B15744.64;41194 B15744.55;45435 B15744.65;36168 B15744.25;45627 B15744.26;42135 B15744.27;46227 B15744.28;41917 B15744.80;46373 B15744.66;46367 B15744.47;46433 B15744.48;42227 B15744.78;46473 B15744.30;46455 B15744.31;46556 B15744.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13505 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (349175) 33554432, degreeTerms% "13505 1;13506 -1;27001 -1;38305 -1;38339 -1;44911 -1;29823 -1;40995 -1;41005 -1;45318 -1;33431 -1;41233 -1;45154 -1;45416 -1;36175 -1;42148 -1;45637 -1;46206 -1;33383 -1;45135 -1;41194 -1;45435 -1;36168 -1;45627 -1;42135 -1;46227 -1;41917 -1;46373 -1;46367 -1;46433 -1;42227 -1;46473 -1;46455 -1;46556 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13506 B15744.0;27001 B15744.75;38305 B15744.58;38339 B15744.59;44911 B15744.60;29823 B15744.77;40995 B15744.18;41005 B15744.19;45318 B15744.20;33431 B15744.41;41233 B15744.42;45154 B15744.43;45416 B15744.44;36175 B15744.21;42148 B15744.22;45637 B15744.23;46206 B15744.24;33383 B15744.53;45135 B15744.64;41194 B15744.55;45435 B15744.65;36168 B15744.25;45627 B15744.26;42135 B15744.27;46227 B15744.28;41917 B15744.80;46373 B15744.66;46367 B15744.47;46433 B15744.48;42227 B15744.78;46473 B15744.30;46455 B15744.31;46556 B15744.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13512 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1388365) 67108864, degreeTerms% "13512 1;13518 -1;22964 -1;23964 -1;29147 -1;33943 -1;29353 -1;34035 -1;35916 -1;40016 -1;31422 -1;34080 -1;38964 -1;40058 -1;39454 -1;40640 -1;44347 -1;44611 -1;38307 -1;44912 -1;41003 -1;45319 -1;41220 -1;45414 -1;42151 -1;46209 -1;45145 -1;45448 -1;45649 -1;46244 -1;46376 -1;46434 -1;46476 -1;46557 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13518 B15744.0;22964 B15744.62;23964 B15744.63;29147 B15744.2;33943 B15744.4;29353 B15744.34;34035 B15744.36;35916 B15744.6;40016 B15744.8;31422 B15744.50;34080 B15744.52;38964 B15744.10;40058 B15744.12;39454 B15744.38;40640 B15744.40;44347 B15744.14;44611 B15744.16;38307 B15744.58;44912 B15744.60;41003 B15744.18;45319 B15744.20;41220 B15744.42;45414 B15744.44;42151 B15744.22;46209 B15744.24;45145 B15744.54;45448 B15744.56;45649 B15744.26;46244 B15744.28;46376 B15744.66;46434 B15744.48;46476 B15744.30;46557 B15744.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13512 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1305257) 33554432, degreeTerms% "13512 1;13517 -1;22994 -1;23964 -1;29181 -1;33943 -1;31454 -1;34035 -1;39002 -1;40016 -1;29400 -1;34080 -1;35945 -1;40058 -1;39488 -1;40640 -1;44374 -1;44611 -1;38346 -1;44912 -1;41024 -1;45319 -1;45147 -1;45414 -1;45639 -1;46209 -1;41224 -1;45448 -1;42172 -1;46244 -1;46382 -1;46434 -1;46493 -1;46557 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13517 B15744.0;22994 B15744.70;23964 B15744.63;29181 B15744.3;33943 B15744.4;31454 B15744.35;34035 B15744.36;39002 B15744.7;40016 B15744.8;29400 B15744.51;34080 B15744.52;35945 B15744.11;40058 B15744.12;39488 B15744.39;40640 B15744.40;44374 B15744.15;44611 B15744.16;38346 B15744.59;44912 B15744.60;41024 B15744.19;45319 B15744.20;45147 B15744.71;45414 B15744.44;45639 B15744.23;46209 B15744.24;41224 B15744.55;45448 B15744.56;42172 B15744.27;46244 B15744.28;46382 B15744.81;46434 B15744.48;46493 B15744.31;46557 B15744.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13512 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-916373) 8388608, degreeTerms% "13512 1;13516 -1;25704 -1;29147 -1;29181 -1;33943 -1;29770 -1;35916 -1;39002 -1;40016 -1;29779 -1;38964 -1;35945 -1;40058 -1;40926 -1;44347 -1;44374 -1;44611 -1;29837 -1;41003 -1;41024 -1;45319 -1;36177 -1;42151 -1;45639 -1;46209 -1;36191 -1;45649 -1;42172 -1;46244 -1;42248 -1;46476 -1;46493 -1;46557 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13516 B15744.0;25704 B15744.1;29147 B15744.2;29181 B15744.3;33943 B15744.4;29770 B15744.5;35916 B15744.6;39002 B15744.7;40016 B15744.8;29779 B15744.9;38964 B15744.10;35945 B15744.11;40058 B15744.12;40926 B15744.13;44347 B15744.14;44374 B15744.15;44611 B15744.16;29837 B15744.17;41003 B15744.18;41024 B15744.19;45319 B15744.20;36177 B15744.21;42151 B15744.22;45639 B15744.23;46209 B15744.24;36191 B15744.25;45649 B15744.26;42172 B15744.27;46244 B15744.28;42248 B15744.29;46476 B15744.30;46493 B15744.31;46557 B15744.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13512 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2466307) 67108864, degreeTerms% "13512 1;13515 -1;26182 -1;29353 -1;31454 -1;34035 -1;29770 -1;35916 -1;39002 -1;40016 -1;37059 -1;39454 -1;39488 -1;40640 -1;40926 -1;44347 -1;44374 -1;44611 -1;33391 -1;41220 -1;45147 -1;45414 -1;36177 -1;42151 -1;45639 -1;46209 -1;41918 -1;46376 -1;46382 -1;46434 -1;42248 -1;46476 -1;46493 -1;46557 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13515 B15744.0;26182 B15744.33;29353 B15744.34;31454 B15744.35;34035 B15744.36;29770 B15744.5;35916 B15744.6;39002 B15744.7;40016 B15744.8;37059 B15744.37;39454 B15744.38;39488 B15744.39;40640 B15744.40;40926 B15744.13;44347 B15744.14;44374 B15744.15;44611 B15744.16;33391 B15744.41;41220 B15744.42;45147 B15744.71;45414 B15744.44;36177 B15744.21;42151 B15744.22;45639 B15744.23;46209 B15744.24;41918 B15744.82;46376 B15744.66;46382 B15744.81;46434 B15744.48;42248 B15744.29;46476 B15744.30;46493 B15744.31;46557 B15744.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13512 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-459987) 8388608, degreeTerms% "13512 1;13514 -1;26185 -1;31422 -1;29400 -1;34080 -1;29779 -1;38964 -1;35945 -1;40058 -1;37059 -1;39454 -1;39488 -1;40640 -1;40926 -1;44347 -1;44374 -1;44611 -1;33393 -1;45145 -1;41224 -1;45448 -1;36191 -1;45649 -1;42172 -1;46244 -1;41918 -1;46376 -1;46382 -1;46434 -1;42248 -1;46476 -1;46493 -1;46557 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13514 B15744.0;26185 B15744.49;31422 B15744.50;29400 B15744.51;34080 B15744.52;29779 B15744.9;38964 B15744.10;35945 B15744.11;40058 B15744.12;37059 B15744.37;39454 B15744.38;39488 B15744.39;40640 B15744.40;40926 B15744.13;44347 B15744.14;44374 B15744.15;44611 B15744.16;33393 B15744.53;45145 B15744.54;41224 B15744.55;45448 B15744.56;36191 B15744.25;45649 B15744.26;42172 B15744.27;46244 B15744.28;41918 B15744.82;46376 B15744.66;46382 B15744.81;46434 B15744.48;42248 B15744.29;46476 B15744.30;46493 B15744.31;46557 B15744.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13512 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-516785) 67108864, degreeTerms% "13512 1;13513 -1;27007 -1;38307 -1;38346 -1;44912 -1;29837 -1;41003 -1;41024 -1;45319 -1;33391 -1;41220 -1;45147 -1;45414 -1;36177 -1;42151 -1;45639 -1;46209 -1;33393 -1;45145 -1;41224 -1;45448 -1;36191 -1;45649 -1;42172 -1;46244 -1;41918 -1;46376 -1;46382 -1;46434 -1;42248 -1;46476 -1;46493 -1;46557 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13513 B15744.0;27007 B15744.57;38307 B15744.58;38346 B15744.59;44912 B15744.60;29837 B15744.17;41003 B15744.18;41024 B15744.19;45319 B15744.20;33391 B15744.41;41220 B15744.42;45147 B15744.71;45414 B15744.44;36177 B15744.21;42151 B15744.22;45639 B15744.23;46209 B15744.24;33393 B15744.53;45145 B15744.54;41224 B15744.55;45448 B15744.56;36191 B15744.25;45649 B15744.26;42172 B15744.27;46244 B15744.28;41918 B15744.82;46376 B15744.66;46382 B15744.81;46434 B15744.48;42248 B15744.29;46476 B15744.30;46493 B15744.31;46557 B15744.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13519 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1015589) 67108864, degreeTerms% "13519 1;13525 -1;22965 -1;23965 -1;29148 -1;33944 -1;29358 -1;34038 -1;35926 -1;40029 -1;31407 -1;34068 -1;38966 -1;40059 -1;39436 -1;40625 -1;44349 -1;44612 -1;38308 -1;44913 -1;41049 -1;45320 -1;41249 -1;45420 -1;42217 -1;46213 -1;45128 -1;45440 -1;45662 -1;46252 -1;46379 -1;46435 -1;46499 -1;46558 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13525 B15744.0;22965 B15744.62;23965 B15744.63;29148 B15744.2;33944 B15744.4;29358 B15744.34;34038 B15744.36;35926 B15744.6;40029 B15744.8;31407 B15744.50;34068 B15744.52;38966 B15744.10;40059 B15744.12;39436 B15744.38;40625 B15744.40;44349 B15744.14;44612 B15744.16;38308 B15744.58;44913 B15744.60;41049 B15744.18;45320 B15744.20;41249 B15744.42;45420 B15744.83;42217 B15744.22;46213 B15744.84;45128 B15744.54;45440 B15744.56;45662 B15744.26;46252 B15744.28;46379 B15744.46;46435 B15744.48;46499 B15744.85;46558 B15744.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13519 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-80213) 33554432, degreeTerms% "13519 1;13524 -1;22995 -1;23965 -1;29197 -1;33944 -1;31467 -1;34038 -1;39004 -1;40029 -1;29385 -1;34068 -1;35953 -1;40059 -1;39478 -1;40625 -1;44376 -1;44612 -1;38350 -1;44913 -1;41067 -1;45320 -1;45162 -1;45420 -1;45679 -1;46213 -1;41198 -1;45440 -1;42195 -1;46252 -1;46388 -1;46435 -1;46504 -1;46558 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13524 B15744.0;22995 B15744.70;23965 B15744.63;29197 B15744.3;33944 B15744.4;31467 B15744.35;34038 B15744.36;39004 B15744.7;40029 B15744.8;29385 B15744.51;34068 B15744.52;35953 B15744.11;40059 B15744.12;39478 B15744.39;40625 B15744.40;44376 B15744.15;44612 B15744.16;38350 B15744.59;44913 B15744.60;41067 B15744.19;45320 B15744.20;45162 B15744.43;45420 B15744.83;45679 B15744.23;46213 B15744.84;41198 B15744.55;45440 B15744.56;42195 B15744.27;46252 B15744.28;46388 B15744.81;46435 B15744.48;46504 B15744.31;46558 B15744.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13519 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-279175) 67108864, degreeTerms% "13519 1;13523 -1;25717 -1;29148 -1;29197 -1;33944 -1;29817 -1;35926 -1;39004 -1;40029 -1;29799 -1;38966 -1;35953 -1;40059 -1;40942 -1;44349 -1;44376 -1;44612 -1;29856 -1;41049 -1;41067 -1;45320 -1;36215 -1;42217 -1;45679 -1;46213 -1;36203 -1;45662 -1;42195 -1;46252 -1;42272 -1;46499 -1;46504 -1;46558 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13523 B15744.0;25717 B15744.1;29148 B15744.2;29197 B15744.3;33944 B15744.4;29817 B15744.5;35926 B15744.6;39004 B15744.7;40029 B15744.8;29799 B15744.9;38966 B15744.10;35953 B15744.11;40059 B15744.12;40942 B15744.76;44349 B15744.14;44376 B15744.15;44612 B15744.16;29856 B15744.77;41049 B15744.18;41067 B15744.19;45320 B15744.20;36215 B15744.21;42217 B15744.22;45679 B15744.23;46213 B15744.84;36203 B15744.25;45662 B15744.26;42195 B15744.27;46252 B15744.28;42272 B15744.78;46499 B15744.85;46504 B15744.31;46558 B15744.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13519 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-294381) 33554432, degreeTerms% "13519 1;13522 -1;26206 -1;29358 -1;31467 -1;34038 -1;29817 -1;35926 -1;39004 -1;40029 -1;37061 -1;39436 -1;39478 -1;40625 -1;40942 -1;44349 -1;44376 -1;44612 -1;33439 -1;41249 -1;45162 -1;45420 -1;36215 -1;42217 -1;45679 -1;46213 -1;41919 -1;46379 -1;46388 -1;46435 -1;42272 -1;46499 -1;46504 -1;46558 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13522 B15744.0;26206 B15744.33;29358 B15744.34;31467 B15744.35;34038 B15744.36;29817 B15744.5;35926 B15744.6;39004 B15744.7;40029 B15744.8;37061 B15744.79;39436 B15744.38;39478 B15744.39;40625 B15744.40;40942 B15744.76;44349 B15744.14;44376 B15744.15;44612 B15744.16;33439 B15744.41;41249 B15744.42;45162 B15744.43;45420 B15744.83;36215 B15744.21;42217 B15744.22;45679 B15744.23;46213 B15744.84;41919 B15744.86;46379 B15744.46;46388 B15744.81;46435 B15744.48;42272 B15744.78;46499 B15744.85;46504 B15744.31;46558 B15744.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13519 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-219823) 16777216, degreeTerms% "13519 1;13521 -1;26171 -1;31407 -1;29385 -1;34068 -1;29799 -1;38966 -1;35953 -1;40059 -1;37061 -1;39436 -1;39478 -1;40625 -1;40942 -1;44349 -1;44376 -1;44612 -1;33395 -1;45128 -1;41198 -1;45440 -1;36203 -1;45662 -1;42195 -1;46252 -1;41919 -1;46379 -1;46388 -1;46435 -1;42272 -1;46499 -1;46504 -1;46558 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13521 B15744.0;26171 B15744.49;31407 B15744.50;29385 B15744.51;34068 B15744.52;29799 B15744.9;38966 B15744.10;35953 B15744.11;40059 B15744.12;37061 B15744.79;39436 B15744.38;39478 B15744.39;40625 B15744.40;40942 B15744.76;44349 B15744.14;44376 B15744.15;44612 B15744.16;33395 B15744.53;45128 B15744.54;41198 B15744.55;45440 B15744.56;36203 B15744.25;45662 B15744.26;42195 B15744.27;46252 B15744.28;41919 B15744.86;46379 B15744.46;46388 B15744.81;46435 B15744.48;42272 B15744.78;46499 B15744.85;46504 B15744.31;46558 B15744.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13519 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-347603) 33554432, degreeTerms% "13519 1;13520 -1;27012 -1;38308 -1;38350 -1;44913 -1;29856 -1;41049 -1;41067 -1;45320 -1;33439 -1;41249 -1;45162 -1;45420 -1;36215 -1;42217 -1;45679 -1;46213 -1;33395 -1;45128 -1;41198 -1;45440 -1;36203 -1;45662 -1;42195 -1;46252 -1;41919 -1;46379 -1;46388 -1;46435 -1;42272 -1;46499 -1;46504 -1;46558 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13520 B15744.0;27012 B15744.75;38308 B15744.58;38350 B15744.59;44913 B15744.60;29856 B15744.77;41049 B15744.18;41067 B15744.19;45320 B15744.20;33439 B15744.41;41249 B15744.42;45162 B15744.43;45420 B15744.83;36215 B15744.21;42217 B15744.22;45679 B15744.23;46213 B15744.84;33395 B15744.53;45128 B15744.54;41198 B15744.55;45440 B15744.56;36203 B15744.25;45662 B15744.26;42195 B15744.27;46252 B15744.28;41919 B15744.86;46379 B15744.46;46388 B15744.81;46435 B15744.48;42272 B15744.78;46499 B15744.85;46504 B15744.31;46558 B15744.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13526 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3294419) 67108864, degreeTerms% "13526 1;13532 -1;22966 -1;23966 -1;29149 -1;33946 -1;29359 -1;34040 -1;35919 -1;40030 -1;31409 -1;34071 -1;38968 -1;40061 -1;39439 -1;40627 -1;44351 -1;44613 -1;38289 -1;44895 -1;41043 -1;45321 -1;41238 -1;45421 -1;42210 -1;46214 -1;45132 -1;45442 -1;45667 -1;46253 -1;46380 -1;46436 -1;46500 -1;46559 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13532 B15744.0;22966 B15744.62;23966 B15744.63;29149 B15744.2;33946 B15744.4;29359 B15744.34;34040 B15744.36;35919 B15744.6;40030 B15744.8;31409 B15744.50;34071 B15744.52;38968 B15744.10;40061 B15744.12;39439 B15744.38;40627 B15744.40;44351 B15744.14;44613 B15744.16;38289 B15744.58;44895 B15744.60;41043 B15744.18;45321 B15744.20;41238 B15744.42;45421 B15744.83;42210 B15744.22;46214 B15744.24;45132 B15744.54;45442 B15744.56;45667 B15744.26;46253 B15744.69;46380 B15744.46;46436 B15744.48;46500 B15744.85;46559 B15744.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13526 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-81953) 2097152, degreeTerms% "13526 1;13531 -1;22996 -1;23966 -1;29198 -1;33946 -1;31468 -1;34040 -1;39005 -1;40030 -1;29390 -1;34071 -1;35955 -1;40061 -1;39480 -1;40627 -1;44377 -1;44613 -1;38330 -1;44895 -1;41062 -1;45321 -1;45159 -1;45421 -1;45676 -1;46214 -1;41207 -1;45442 -1;42201 -1;46253 -1;46392 -1;46436 -1;46506 -1;46559 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13531 B15744.0;22996 B15744.70;23966 B15744.63;29198 B15744.3;33946 B15744.4;31468 B15744.35;34040 B15744.36;39005 B15744.7;40030 B15744.8;29390 B15744.51;34071 B15744.52;35955 B15744.11;40061 B15744.12;39480 B15744.39;40627 B15744.40;44377 B15744.15;44613 B15744.16;38330 B15744.59;44895 B15744.60;41062 B15744.19;45321 B15744.20;45159 B15744.43;45421 B15744.83;45676 B15744.23;46214 B15744.24;41207 B15744.55;45442 B15744.56;42201 B15744.27;46253 B15744.69;46392 B15744.81;46436 B15744.48;46506 B15744.31;46559 B15744.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15776
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15792

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13526 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2758021) 33554432, degreeTerms% "13526 1;13530 -1;25718 -1;29149 -1;29198 -1;33946 -1;29815 -1;35919 -1;39005 -1;40030 -1;29804 -1;38968 -1;35955 -1;40061 -1;40947 -1;44351 -1;44377 -1;44613 -1;29850 -1;41043 -1;41062 -1;45321 -1;36211 -1;42210 -1;45676 -1;46214 -1;36206 -1;45667 -1;42201 -1;46253 -1;42264 -1;46500 -1;46506 -1;46559 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13530 B15744.0;25718 B15744.1;29149 B15744.2;29198 B15744.3;33946 B15744.4;29815 B15744.5;35919 B15744.6;39005 B15744.7;40030 B15744.8;29804 B15744.9;38968 B15744.10;35955 B15744.11;40061 B15744.12;40947 B15744.76;44351 B15744.14;44377 B15744.15;44613 B15744.16;29850 B15744.17;41043 B15744.18;41062 B15744.19;45321 B15744.20;36211 B15744.21;42210 B15744.22;45676 B15744.23;46214 B15744.24;36206 B15744.25;45667 B15744.26;42201 B15744.27;46253 B15744.69;42264 B15744.29;46500 B15744.85;46506 B15744.31;46559 B15744.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13526 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1642817) 33554432, degreeTerms% "13526 1;13529 -1;26202 -1;29359 -1;31468 -1;34040 -1;29815 -1;35919 -1;39005 -1;40030 -1;37070 -1;39439 -1;39480 -1;40627 -1;40947 -1;44351 -1;44377 -1;44613 -1;33418 -1;41238 -1;45159 -1;45421 -1;36211 -1;42210 -1;45676 -1;46214 -1;41912 -1;46380 -1;46392 -1;46436 -1;42264 -1;46500 -1;46506 -1;46559 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13529 B15744.0;26202 B15744.33;29359 B15744.34;31468 B15744.35;34040 B15744.36;29815 B15744.5;35919 B15744.6;39005 B15744.7;40030 B15744.8;37070 B15744.79;39439 B15744.38;39480 B15744.39;40627 B15744.40;40947 B15744.76;44351 B15744.14;44377 B15744.15;44613 B15744.16;33418 B15744.41;41238 B15744.42;45159 B15744.43;45421 B15744.83;36211 B15744.21;42210 B15744.22;45676 B15744.23;46214 B15744.24;41912 B15744.82;46380 B15744.46;46392 B15744.81;46436 B15744.48;42264 B15744.29;46500 B15744.85;46506 B15744.31;46559 B15744.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13526 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1761025) 67108864, degreeTerms% "13526 1;13528 -1;26179 -1;31409 -1;29390 -1;34071 -1;29804 -1;38968 -1;35955 -1;40061 -1;37070 -1;39439 -1;39480 -1;40627 -1;40947 -1;44351 -1;44377 -1;44613 -1;33398 -1;45132 -1;41207 -1;45442 -1;36206 -1;45667 -1;42201 -1;46253 -1;41912 -1;46380 -1;46392 -1;46436 -1;42264 -1;46500 -1;46506 -1;46559 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13528 B15744.0;26179 B15744.49;31409 B15744.50;29390 B15744.51;34071 B15744.52;29804 B15744.9;38968 B15744.10;35955 B15744.11;40061 B15744.12;37070 B15744.79;39439 B15744.38;39480 B15744.39;40627 B15744.40;40947 B15744.76;44351 B15744.14;44377 B15744.15;44613 B15744.16;33398 B15744.53;45132 B15744.54;41207 B15744.55;45442 B15744.56;36206 B15744.25;45667 B15744.26;42201 B15744.27;46253 B15744.69;41912 B15744.82;46380 B15744.46;46392 B15744.81;46436 B15744.48;42264 B15744.29;46500 B15744.85;46506 B15744.31;46559 B15744.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13526 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (966967) 67108864, degreeTerms% "13526 1;13527 -1;26992 -1;38289 -1;38330 -1;44895 -1;29850 -1;41043 -1;41062 -1;45321 -1;33418 -1;41238 -1;45159 -1;45421 -1;36211 -1;42210 -1;45676 -1;46214 -1;33398 -1;45132 -1;41207 -1;45442 -1;36206 -1;45667 -1;42201 -1;46253 -1;41912 -1;46380 -1;46392 -1;46436 -1;42264 -1;46500 -1;46506 -1;46559 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13527 B15744.0;26992 B15744.57;38289 B15744.58;38330 B15744.59;44895 B15744.60;29850 B15744.17;41043 B15744.18;41062 B15744.19;45321 B15744.20;33418 B15744.41;41238 B15744.42;45159 B15744.43;45421 B15744.83;36211 B15744.21;42210 B15744.22;45676 B15744.23;46214 B15744.24;33398 B15744.53;45132 B15744.54;41207 B15744.55;45442 B15744.56;36206 B15744.25;45667 B15744.26;42201 B15744.27;46253 B15744.69;41912 B15744.82;46380 B15744.46;46392 B15744.81;46436 B15744.48;42264 B15744.29;46500 B15744.85;46506 B15744.31;46559 B15744.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13533 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-389895) 16777216, degreeTerms% "13533 1;13537 -1;22969 -1;23967 -1;29155 -1;33947 -1;29361 -1;34041 -2;35932 -1;40032 -2;31415 -1;38970 -1;39440 -1;40628 -1;44353 -1;44614 -1;38315 -1;44914 -1;41053 -1;45322 -1;41204 -1;45423 -2;42199 -1;46220 -2;45139 -1;45666 -1;46383 -1;46437 -1;46501 -1;46560 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13537 B15744.61;22969 B15744.62;23967 B15744.63;29155 B15744.2;33947 B15744.4;29361 B15744.34;34041 B15744.36;35932 B15744.6;40032 B15744.8;31415 B15744.50;34041 B15744.52;38970 B15744.10;40032 B15744.12;39440 B15744.38;40628 B15744.40;44353 B15744.14;44614 B15744.16;38315 B15744.58;44914 B15744.60;41053 B15744.18;45322 B15744.20;41204 B15744.42;45423 B15744.83;42199 B15744.22;46220 B15744.84;45139 B15744.54;45423 B15744.56;45666 B15744.26;46220 B15744.69;46383 B15744.46;46437 B15744.48;46501 B15744.85;46560 B15744.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13533 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-389895) 16777216, degreeTerms% "13533 1;13537 -1;22969 -1;23967 -1;29155 -1;33947 -1;31415 -1;34041 -2;38970 -1;40032 -2;29361 -1;35932 -1;39440 -1;40628 -1;44353 -1;44614 -1;38315 -1;44914 -1;41053 -1;45322 -1;45139 -1;45423 -2;45666 -1;46220 -2;41204 -1;42199 -1;46383 -1;46437 -1;46501 -1;46560 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13537 B15744.61;22969 B15744.62;23967 B15744.63;29155 B15744.2;33947 B15744.4;29361 B15744.34;34041 B15744.36;35932 B15744.6;40032 B15744.8;31415 B15744.50;34041 B15744.52;38970 B15744.10;40032 B15744.12;39440 B15744.38;40628 B15744.40;44353 B15744.14;44614 B15744.16;38315 B15744.58;44914 B15744.60;41053 B15744.18;45322 B15744.20;41204 B15744.42;45423 B15744.83;42199 B15744.22;46220 B15744.84;45139 B15744.54;45423 B15744.56;45666 B15744.26;46220 B15744.69;46383 B15744.46;46437 B15744.48;46501 B15744.85;46560 B15744.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13533 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-696555) 33554432, degreeTerms% "13533 1;13536 -1;25719 -1;29155 -2;33947 -1;29803 -2;35932 -2;38970 -2;40032 -2;40944 -1;44353 -2;44614 -1;29857 -1;41053 -2;45322 -1;36208 -2;42199 -2;45666 -2;46220 -2;42273 -1;46501 -2;46560 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13536 B15744.0;25719 B15744.1;29155 B15744.2;29155 B15744.3;33947 B15744.4;29803 B15744.5;35932 B15744.6;38970 B15744.7;40032 B15744.8;29803 B15744.9;38970 B15744.10;35932 B15744.11;40032 B15744.12;40944 B15744.13;44353 B15744.14;44353 B15744.15;44614 B15744.16;29857 B15744.17;41053 B15744.18;41053 B15744.19;45322 B15744.20;36208 B15744.21;42199 B15744.22;45666 B15744.23;46220 B15744.84;36208 B15744.25;45666 B15744.26;42199 B15744.27;46220 B15744.69;42273 B15744.29;46501 B15744.85;46501 B15744.87;46560 B15744.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13533 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2294465) 67108864, degreeTerms% "13533 1;13535 -1;26176 -1;29361 -1;31415 -1;34041 -1;29803 -1;35932 -1;38970 -1;40032 -1;37064 -1;39440 -2;40628 -1;40944 -1;44353 -2;44614 -1;33403 -1;41204 -1;45139 -1;45423 -1;36208 -1;42199 -1;45666 -1;46220 -1;41921 -1;46383 -2;46437 -1;42273 -1;46501 -2;46560 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13535 B15744.61;26176 B15744.33;29361 B15744.34;31415 B15744.35;34041 B15744.36;29803 B15744.5;35932 B15744.6;38970 B15744.7;40032 B15744.8;37064 B15744.37;39440 B15744.38;39440 B15744.39;40628 B15744.40;40944 B15744.13;44353 B15744.14;44353 B15744.15;44614 B15744.16;33403 B15744.41;41204 B15744.42;45139 B15744.71;45423 B15744.83;36208 B15744.21;42199 B15744.22;45666 B15744.23;46220 B15744.84;41921 B15744.86;46383 B15744.46;46383 B15744.72;46437 B15744.48;42273 B15744.29;46501 B15744.85;46501 B15744.87;46560 B15744.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13533 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2294465) 67108864, degreeTerms% "13533 1;13535 -1;26176 -1;31415 -1;29361 -1;34041 -1;29803 -1;38970 -1;35932 -1;40032 -1;37064 -1;39440 -2;40628 -1;40944 -1;44353 -2;44614 -1;33403 -1;45139 -1;41204 -1;45423 -1;36208 -1;45666 -1;42199 -1;46220 -1;41921 -1;46383 -2;46437 -1;42273 -1;46501 -2;46560 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13535 B15744.61;26176 B15744.33;29361 B15744.34;31415 B15744.35;34041 B15744.36;29803 B15744.5;35932 B15744.6;38970 B15744.7;40032 B15744.8;37064 B15744.37;39440 B15744.38;39440 B15744.39;40628 B15744.40;40944 B15744.13;44353 B15744.14;44353 B15744.15;44614 B15744.16;33403 B15744.41;41204 B15744.42;45139 B15744.71;45423 B15744.83;36208 B15744.21;42199 B15744.22;45666 B15744.23;46220 B15744.84;41921 B15744.86;46383 B15744.46;46383 B15744.72;46437 B15744.48;42273 B15744.29;46501 B15744.85;46501 B15744.87;46560 B15744.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13533 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1037035) 33554432, degreeTerms% "13533 1;13534 -1;27013 -1;38315 -2;44914 -1;29857 -1;41053 -2;45322 -1;33403 -2;41204 -2;45139 -2;45423 -2;36208 -2;42199 -2;45666 -2;46220 -2;41921 -1;46383 -2;46437 -1;42273 -1;46501 -2;46560 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13534 B15744.0;27013 B15744.57;38315 B15744.58;38315 B15744.59;44914 B15744.60;29857 B15744.17;41053 B15744.18;41053 B15744.19;45322 B15744.20;33403 B15744.41;41204 B15744.42;45139 B15744.71;45423 B15744.83;36208 B15744.21;42199 B15744.22;45666 B15744.23;46220 B15744.84;33403 B15744.53;45139 B15744.54;41204 B15744.55;45423 B15744.56;36208 B15744.25;45666 B15744.26;42199 B15744.27;46220 B15744.69;41921 B15744.86;46383 B15744.46;46383 B15744.72;46437 B15744.48;42273 B15744.29;46501 B15744.85;46501 B15744.87;46560 B15744.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13538 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-923335) 16777216, degreeTerms% "13538 1;13544 -1;22970 -1;23968 -1;29156 -1;33949 -1;29366 -1;34044 -1;35935 -1;40034 -1;31416 -1;34060 -1;38971 -1;40042 -1;39442 -1;40630 -1;44354 -1;44615 -1;38310 -1;44899 -1;41051 -1;45323 -1;41252 -1;45425 -1;42219 -1;46221 -1;45133 -1;45423 -1;45665 -1;46220 -1;46385 -1;46438 -1;46502 -1;46561 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13544 B15744.0;22970 B15744.62;23968 B15744.63;29156 B15744.2;33949 B15744.4;29366 B15744.34;34044 B15744.36;35935 B15744.6;40034 B15744.8;31416 B15744.50;34060 B15744.52;38971 B15744.10;40042 B15744.12;39442 B15744.38;40630 B15744.40;44354 B15744.14;44615 B15744.16;38310 B15744.58;44899 B15744.73;41051 B15744.18;45323 B15744.20;41252 B15744.42;45425 B15744.83;42219 B15744.22;46221 B15744.84;45133 B15744.54;45423 B15744.65;45665 B15744.26;46220 B15744.28;46385 B15744.46;46438 B15744.48;46502 B15744.85;46561 B15744.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13538 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3657977) 67108864, degreeTerms% "13538 1;13543 -1;22977 -1;23968 -1;29164 -1;33949 -1;31434 -1;34044 -1;38989 -1;40034 -1;29370 -1;34060 -1;35923 -1;40042 -1;39470 -1;40630 -1;44363 -1;44615 -1;38296 -1;44899 -1;41047 -1;45323 -1;45157 -1;45425 -1;45680 -1;46221 -1;41202 -1;45423 -1;42197 -1;46220 -1;46390 -1;46438 -1;46505 -1;46561 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13543 B15744.0;22977 B15744.70;23968 B15744.63;29164 B15744.3;33949 B15744.4;31434 B15744.35;34044 B15744.36;38989 B15744.7;40034 B15744.8;29370 B15744.51;34060 B15744.52;35923 B15744.11;40042 B15744.12;39470 B15744.39;40630 B15744.40;44363 B15744.15;44615 B15744.16;38296 B15744.59;44899 B15744.73;41047 B15744.19;45323 B15744.20;45157 B15744.71;45425 B15744.83;45680 B15744.23;46221 B15744.84;41202 B15744.55;45423 B15744.65;42197 B15744.27;46220 B15744.28;46390 B15744.81;46438 B15744.48;46505 B15744.87;46561 B15744.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13538 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-136319) 2097152, degreeTerms% "13538 1;13542 -1;25720 -1;29156 -1;29164 -1;33949 -1;29818 -1;35935 -1;38989 -1;40034 -1;29802 -1;38971 -1;35923 -1;40042 -1;40946 -1;44354 -1;44363 -1;44615 -1;29849 -1;41051 -1;41047 -1;45323 -1;36214 -1;42219 -1;45680 -1;46221 -1;36205 -1;45665 -1;42197 -1;46220 -1;42262 -1;46502 -1;46505 -1;46561 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13542 B15744.0;25720 B15744.1;29156 B15744.2;29164 B15744.3;33949 B15744.4;29818 B15744.5;35935 B15744.6;38989 B15744.7;40034 B15744.8;29802 B15744.9;38971 B15744.10;35923 B15744.11;40042 B15744.12;40946 B15744.76;44354 B15744.14;44363 B15744.15;44615 B15744.16;29849 B15744.77;41051 B15744.18;41047 B15744.19;45323 B15744.20;36214 B15744.21;42219 B15744.22;45680 B15744.23;46221 B15744.84;36205 B15744.25;45665 B15744.26;42197 B15744.27;46220 B15744.28;42262 B15744.78;46502 B15744.85;46505 B15744.87;46561 B15744.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13538 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1666271) 67108864, degreeTerms% "13538 1;13541 -1;26209 -1;29366 -1;31434 -1;34044 -1;29818 -1;35935 -1;38989 -1;40034 -1;37068 -1;39442 -1;39470 -1;40630 -1;40946 -1;44354 -1;44363 -1;44615 -1;33424 -1;41252 -1;45157 -1;45425 -1;36214 -1;42219 -1;45680 -1;46221 -1;41910 -1;46385 -1;46390 -1;46438 -1;42262 -1;46502 -1;46505 -1;46561 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13541 B15744.0;26209 B15744.33;29366 B15744.34;31434 B15744.35;34044 B15744.36;29818 B15744.5;35935 B15744.6;38989 B15744.7;40034 B15744.8;37068 B15744.79;39442 B15744.38;39470 B15744.39;40630 B15744.40;40946 B15744.76;44354 B15744.14;44363 B15744.15;44615 B15744.16;33424 B15744.41;41252 B15744.42;45157 B15744.71;45425 B15744.83;36214 B15744.21;42219 B15744.22;45680 B15744.23;46221 B15744.84;41910 B15744.86;46385 B15744.46;46390 B15744.81;46438 B15744.48;42262 B15744.78;46502 B15744.85;46505 B15744.87;46561 B15744.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13538 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-65501) 2097152, degreeTerms% "13538 1;13540 -1;26175 -1;31416 -1;29370 -1;34060 -1;29802 -1;38971 -1;35923 -1;40042 -1;37068 -1;39442 -1;39470 -1;40630 -1;40946 -1;44354 -1;44363 -1;44615 -1;33397 -1;45133 -1;41202 -1;45423 -1;36205 -1;45665 -1;42197 -1;46220 -1;41910 -1;46385 -1;46390 -1;46438 -1;42262 -1;46502 -1;46505 -1;46561 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13540 B15744.0;26175 B15744.49;31416 B15744.50;29370 B15744.51;34060 B15744.52;29802 B15744.9;38971 B15744.10;35923 B15744.11;40042 B15744.12;37068 B15744.79;39442 B15744.38;39470 B15744.39;40630 B15744.40;40946 B15744.76;44354 B15744.14;44363 B15744.15;44615 B15744.16;33397 B15744.53;45133 B15744.54;41202 B15744.55;45423 B15744.65;36205 B15744.25;45665 B15744.26;42197 B15744.27;46220 B15744.28;41910 B15744.86;46385 B15744.46;46390 B15744.81;46438 B15744.48;42262 B15744.78;46502 B15744.85;46505 B15744.87;46561 B15744.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13538 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (217105) 16777216, degreeTerms% "13538 1;13539 -1;26991 -1;38310 -1;38296 -1;44899 -1;29849 -1;41051 -1;41047 -1;45323 -1;33424 -1;41252 -1;45157 -1;45425 -1;36214 -1;42219 -1;45680 -1;46221 -1;33397 -1;45133 -1;41202 -1;45423 -1;36205 -1;45665 -1;42197 -1;46220 -1;41910 -1;46385 -1;46390 -1;46438 -1;42262 -1;46502 -1;46505 -1;46561 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13539 B15744.0;26991 B15744.75;38310 B15744.58;38296 B15744.59;44899 B15744.73;29849 B15744.77;41051 B15744.18;41047 B15744.19;45323 B15744.20;33424 B15744.41;41252 B15744.42;45157 B15744.71;45425 B15744.83;36214 B15744.21;42219 B15744.22;45680 B15744.23;46221 B15744.84;33397 B15744.53;45133 B15744.54;41202 B15744.55;45423 B15744.65;36205 B15744.25;45665 B15744.26;42197 B15744.27;46220 B15744.28;41910 B15744.86;46385 B15744.46;46390 B15744.81;46438 B15744.48;42262 B15744.78;46502 B15744.85;46505 B15744.87;46561 B15744.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15792
end
