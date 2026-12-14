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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010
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
namespace EN.Certificate.ReplayDegreeRows.Rows15808

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13545 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2082445) 67108864, degreeTerms% "13545 1;13551 -1;22971 -1;23969 -1;29152 -1;33950 -1;29362 -1;34045 -1;35928 -1;40035 -1;31417 -1;34075 -1;38973 -1;40064 -1;39444 -1;40632 -1;44355 -1;44617 -1;38312 -1;44916 -1;41009 -1;45326 -1;41193 -1;45428 -1;42142 -1;46222 -1;45138 -1;45443 -1;45656 -1;46248 -1;46371 -1;46439 -1;46464 -1;46562 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13551 B15744.0;22971 B15744.62;23969 B15744.63;29152 B15744.2;33950 B15744.4;29362 B15744.34;34045 B15744.36;35928 B15744.6;40035 B15744.8;31417 B15744.50;34075 B15744.52;38973 B15744.10;40064 B15744.12;39444 B15744.38;40632 B15744.40;44355 B15744.14;44617 B15744.16;38312 B15744.58;44916 B15744.60;41009 B15744.18;45326 B15744.20;41193 B15744.42;45428 B15744.83;42142 B15744.22;46222 B15744.84;45138 B15744.54;45443 B15744.65;45656 B15744.26;46248 B15744.28;46371 B15744.88;46439 B15744.48;46464 B15744.30;46562 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13545 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2747679) 67108864, degreeTerms% "13545 1;13550 -1;22998 -1;23969 -1;29190 -1;33950 -1;31449 -1;34045 -1;39006 -1;40035 -1;29391 -1;34075 -1;35949 -1;40064 -1;39484 -1;40632 -1;44379 -1;44617 -1;38348 -1;44916 -1;41032 -1;45326 -1;45134 -1;45428 -1;45632 -1;46222 -1;41206 -1;45443 -1;42180 -1;46248 -1;46382 -1;46439 -1;46486 -1;46562 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13550 B15744.0;22998 B15744.70;23969 B15744.63;29190 B15744.3;33950 B15744.4;31449 B15744.35;34045 B15744.36;39006 B15744.7;40035 B15744.8;29391 B15744.51;34075 B15744.52;35949 B15744.11;40064 B15744.12;39484 B15744.39;40632 B15744.40;44379 B15744.15;44617 B15744.16;38348 B15744.59;44916 B15744.60;41032 B15744.19;45326 B15744.20;45134 B15744.43;45428 B15744.83;45632 B15744.23;46222 B15744.84;41206 B15744.55;45443 B15744.65;42180 B15744.27;46248 B15744.28;46382 B15744.47;46439 B15744.48;46486 B15744.31;46562 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13545 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-185867) 16777216, degreeTerms% "13545 1;13549 -1;25708 -1;29152 -1;29190 -1;33950 -1;29763 -1;35928 -1;39006 -1;40035 -1;29786 -1;38973 -1;35949 -1;40064 -1;40919 -1;44355 -1;44379 -1;44617 -1;29830 -1;41009 -1;41032 -1;45326 -1;36173 -1;42142 -1;45632 -1;46222 -1;36185 -1;45656 -1;42180 -1;46248 -1;42235 -1;46464 -1;46486 -1;46562 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13549 B15744.0;25708 B15744.1;29152 B15744.2;29190 B15744.3;33950 B15744.4;29763 B15744.5;35928 B15744.6;39006 B15744.7;40035 B15744.8;29786 B15744.9;38973 B15744.10;35949 B15744.11;40064 B15744.12;40919 B15744.13;44355 B15744.14;44379 B15744.15;44617 B15744.16;29830 B15744.17;41009 B15744.18;41032 B15744.19;45326 B15744.20;36173 B15744.21;42142 B15744.22;45632 B15744.23;46222 B15744.84;36185 B15744.25;45656 B15744.26;42180 B15744.27;46248 B15744.28;42235 B15744.29;46464 B15744.30;46486 B15744.31;46562 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13545 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-390755) 33554432, degreeTerms% "13545 1;13548 -1;26167 -1;29362 -1;31449 -1;34045 -1;29763 -1;35928 -1;39006 -1;40035 -1;37065 -1;39444 -1;39484 -1;40632 -1;40919 -1;44355 -1;44379 -1;44617 -1;33384 -1;41193 -1;45134 -1;45428 -1;36173 -1;42142 -1;45632 -1;46222 -1;41918 -1;46371 -1;46382 -1;46439 -1;42235 -1;46464 -1;46486 -1;46562 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13548 B15744.0;26167 B15744.33;29362 B15744.34;31449 B15744.35;34045 B15744.36;29763 B15744.5;35928 B15744.6;39006 B15744.7;40035 B15744.8;37065 B15744.79;39444 B15744.38;39484 B15744.39;40632 B15744.40;40919 B15744.13;44355 B15744.14;44379 B15744.15;44617 B15744.16;33384 B15744.41;41193 B15744.42;45134 B15744.43;45428 B15744.83;36173 B15744.21;42142 B15744.22;45632 B15744.23;46222 B15744.84;41918 B15744.45;46371 B15744.88;46382 B15744.47;46439 B15744.48;42235 B15744.29;46464 B15744.30;46486 B15744.31;46562 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13545 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (569463) 67108864, degreeTerms% "13545 1;13547 -1;26178 -1;31417 -1;29391 -1;34075 -1;29786 -1;38973 -1;35949 -1;40064 -1;37065 -1;39444 -1;39484 -1;40632 -1;40919 -1;44355 -1;44379 -1;44617 -1;33401 -1;45138 -1;41206 -1;45443 -1;36185 -1;45656 -1;42180 -1;46248 -1;41918 -1;46371 -1;46382 -1;46439 -1;42235 -1;46464 -1;46486 -1;46562 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13547 B15744.0;26178 B15744.49;31417 B15744.50;29391 B15744.51;34075 B15744.52;29786 B15744.9;38973 B15744.10;35949 B15744.11;40064 B15744.12;37065 B15744.79;39444 B15744.38;39484 B15744.39;40632 B15744.40;40919 B15744.13;44355 B15744.14;44379 B15744.15;44617 B15744.16;33401 B15744.53;45138 B15744.54;41206 B15744.55;45443 B15744.65;36185 B15744.25;45656 B15744.26;42180 B15744.27;46248 B15744.28;41918 B15744.45;46371 B15744.88;46382 B15744.47;46439 B15744.48;42235 B15744.29;46464 B15744.30;46486 B15744.31;46562 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13545 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-59649) 67108864, degreeTerms% "13545 1;13546 -1;27004 -1;38312 -1;38348 -1;44916 -1;29830 -1;41009 -1;41032 -1;45326 -1;33384 -1;41193 -1;45134 -1;45428 -1;36173 -1;42142 -1;45632 -1;46222 -1;33401 -1;45138 -1;41206 -1;45443 -1;36185 -1;45656 -1;42180 -1;46248 -1;41918 -1;46371 -1;46382 -1;46439 -1;42235 -1;46464 -1;46486 -1;46562 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13546 B15744.0;27004 B15744.57;38312 B15744.58;38348 B15744.59;44916 B15744.60;29830 B15744.17;41009 B15744.18;41032 B15744.19;45326 B15744.20;33384 B15744.41;41193 B15744.42;45134 B15744.43;45428 B15744.83;36173 B15744.21;42142 B15744.22;45632 B15744.23;46222 B15744.84;33401 B15744.53;45138 B15744.54;41206 B15744.55;45443 B15744.65;36185 B15744.25;45656 B15744.26;42180 B15744.27;46248 B15744.28;41918 B15744.45;46371 B15744.88;46382 B15744.47;46439 B15744.48;42235 B15744.29;46464 B15744.30;46486 B15744.31;46562 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13552 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-224749) 8388608, degreeTerms% "13552 1;13558 -1;22972 -1;23970 -1;29153 -1;33951 -1;29367 -1;34048 -1;35930 -1;40037 -1;31411 -1;34072 -1;38972 -1;40062 -1;39446 -1;40633 -1;44356 -1;44618 -1;38314 -1;44917 -1;41028 -1;45327 -1;41251 -1;45430 -1;42184 -1;46223 -1;45129 -1;45432 -1;45629 -1;46230 -1;46387 -1;46440 -1;46491 -1;46563 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13558 B15744.0;22972 B15744.62;23970 B15744.63;29153 B15744.2;33951 B15744.4;29367 B15744.34;34048 B15744.36;35930 B15744.6;40037 B15744.8;31411 B15744.50;34072 B15744.52;38972 B15744.10;40062 B15744.12;39446 B15744.38;40633 B15744.40;44356 B15744.14;44618 B15744.16;38314 B15744.58;44917 B15744.60;41028 B15744.18;45327 B15744.20;41251 B15744.42;45430 B15744.83;42184 B15744.22;46223 B15744.84;45129 B15744.64;45432 B15744.65;45629 B15744.26;46230 B15744.28;46387 B15744.66;46440 B15744.48;46491 B15744.30;46563 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13552 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1286329) 67108864, degreeTerms% "13552 1;13557 -1;22997 -1;23970 -1;29185 -1;33951 -1;31469 -1;34048 -1;39007 -1;40037 -1;29386 -1;34072 -1;35939 -1;40062 -1;39482 -1;40633 -1;44378 -1;44618 -1;38341 -1;44917 -1;41013 -1;45327 -1;45164 -1;45430 -1;45659 -1;46223 -1;41187 -1;45432 -1;42138 -1;46230 -1;46367 -1;46440 -1;46458 -1;46563 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13557 B15744.0;22997 B15744.70;23970 B15744.63;29185 B15744.3;33951 B15744.4;31469 B15744.35;34048 B15744.36;39007 B15744.7;40037 B15744.8;29386 B15744.51;34072 B15744.52;35939 B15744.11;40062 B15744.12;39482 B15744.39;40633 B15744.40;44378 B15744.15;44618 B15744.16;38341 B15744.59;44917 B15744.60;41013 B15744.19;45327 B15744.20;45164 B15744.43;45430 B15744.83;45659 B15744.23;46223 B15744.84;41187 B15744.55;45432 B15744.65;42138 B15744.27;46230 B15744.28;46367 B15744.81;46440 B15744.48;46458 B15744.31;46563 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13552 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-305927) 16777216, degreeTerms% "13552 1;13556 -1;25710 -1;29153 -1;29185 -1;33951 -1;29790 -1;35930 -1;39007 -1;40037 -1;29759 -1;38972 -1;35939 -1;40062 -1;40917 -1;44356 -1;44378 -1;44618 -1;29829 -1;41028 -1;41013 -1;45327 -1;36188 -1;42184 -1;45659 -1;46223 -1;36170 -1;45629 -1;42138 -1;46230 -1;42233 -1;46491 -1;46458 -1;46563 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13556 B15744.0;25710 B15744.89;29153 B15744.2;29185 B15744.3;33951 B15744.4;29790 B15744.5;35930 B15744.6;39007 B15744.7;40037 B15744.8;29759 B15744.9;38972 B15744.10;35939 B15744.11;40062 B15744.12;40917 B15744.76;44356 B15744.14;44378 B15744.15;44618 B15744.16;29829 B15744.77;41028 B15744.18;41013 B15744.19;45327 B15744.20;36188 B15744.21;42184 B15744.22;45659 B15744.23;46223 B15744.84;36170 B15744.25;45629 B15744.26;42138 B15744.27;46230 B15744.28;42233 B15744.78;46491 B15744.30;46458 B15744.31;46563 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13552 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-541623) 33554432, degreeTerms% "13552 1;13555 -1;26208 -1;29367 -1;31469 -1;34048 -1;29790 -1;35930 -1;39007 -1;40037 -1;37062 -1;39446 -1;39482 -1;40633 -1;40917 -1;44356 -1;44378 -1;44618 -1;33436 -1;41251 -1;45164 -1;45430 -1;36188 -1;42184 -1;45659 -1;46223 -1;41917 -1;46387 -1;46367 -1;46440 -1;42233 -1;46491 -1;46458 -1;46563 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13555 B15744.0;26208 B15744.33;29367 B15744.34;31469 B15744.35;34048 B15744.36;29790 B15744.5;35930 B15744.6;39007 B15744.7;40037 B15744.8;37062 B15744.79;39446 B15744.38;39482 B15744.39;40633 B15744.40;40917 B15744.76;44356 B15744.14;44378 B15744.15;44618 B15744.16;33436 B15744.41;41251 B15744.42;45164 B15744.43;45430 B15744.83;36188 B15744.21;42184 B15744.22;45659 B15744.23;46223 B15744.84;41917 B15744.74;46387 B15744.66;46367 B15744.81;46440 B15744.48;42233 B15744.78;46491 B15744.30;46458 B15744.31;46563 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13552 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1347745) 67108864, degreeTerms% "13552 1;13554 -1;26162 -1;31411 -1;29386 -1;34072 -1;29759 -1;38972 -1;35939 -1;40062 -1;37062 -1;39446 -1;39482 -1;40633 -1;40917 -1;44356 -1;44378 -1;44618 -1;33376 -1;45129 -1;41187 -1;45432 -1;36170 -1;45629 -1;42138 -1;46230 -1;41917 -1;46387 -1;46367 -1;46440 -1;42233 -1;46491 -1;46458 -1;46563 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13554 B15744.0;26162 B15744.49;31411 B15744.50;29386 B15744.51;34072 B15744.52;29759 B15744.9;38972 B15744.10;35939 B15744.11;40062 B15744.12;37062 B15744.79;39446 B15744.38;39482 B15744.39;40633 B15744.40;40917 B15744.76;44356 B15744.14;44378 B15744.15;44618 B15744.16;33376 B15744.53;45129 B15744.64;41187 B15744.55;45432 B15744.65;36170 B15744.25;45629 B15744.26;42138 B15744.27;46230 B15744.28;41917 B15744.74;46387 B15744.66;46367 B15744.81;46440 B15744.48;42233 B15744.78;46491 B15744.30;46458 B15744.31;46563 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13552 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2965151) 67108864, degreeTerms% "13552 1;13553 -1;27003 -1;38314 -1;38341 -1;44917 -1;29829 -1;41028 -1;41013 -1;45327 -1;33436 -1;41251 -1;45164 -1;45430 -1;36188 -1;42184 -1;45659 -1;46223 -1;33376 -1;45129 -1;41187 -1;45432 -1;36170 -1;45629 -1;42138 -1;46230 -1;41917 -1;46387 -1;46367 -1;46440 -1;42233 -1;46491 -1;46458 -1;46563 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13553 B15744.0;27003 B15744.75;38314 B15744.58;38341 B15744.59;44917 B15744.60;29829 B15744.77;41028 B15744.18;41013 B15744.19;45327 B15744.20;33436 B15744.41;41251 B15744.42;45164 B15744.43;45430 B15744.83;36188 B15744.21;42184 B15744.22;45659 B15744.23;46223 B15744.84;33376 B15744.53;45129 B15744.64;41187 B15744.55;45432 B15744.65;36170 B15744.25;45629 B15744.26;42138 B15744.27;46230 B15744.28;41917 B15744.74;46387 B15744.66;46367 B15744.81;46440 B15744.48;42233 B15744.78;46491 B15744.30;46458 B15744.31;46563 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13559 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1114475) 33554432, degreeTerms% "13559 1;13565 -1;22973 -1;23971 -1;29157 -1;33953 -1;29363 -1;34046 -1;35933 -1;40039 -1;31412 -1;34073 -1;38975 -1;40066 -1;39443 -1;40631 -1;44358 -1;44619 -1;38316 -1;44918 -1;41054 -1;45328 -1;41223 -1;45429 -1;42205 -1;46224 -1;45130 -1;45442 -1;45664 -1;46253 -1;46386 -1;46441 -1;46503 -1;46564 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13565 B15744.0;22973 B15744.62;23971 B15744.63;29157 B15744.2;33953 B15744.4;29363 B15744.34;34046 B15744.36;35933 B15744.6;40039 B15744.8;31412 B15744.50;34073 B15744.52;38975 B15744.10;40066 B15744.12;39443 B15744.38;40631 B15744.40;44358 B15744.14;44619 B15744.16;38316 B15744.58;44918 B15744.60;41054 B15744.18;45328 B15744.20;41223 B15744.42;45429 B15744.83;42205 B15744.22;46224 B15744.84;45130 B15744.54;45442 B15744.65;45664 B15744.26;46253 B15744.28;46386 B15744.88;46441 B15744.48;46503 B15744.85;46564 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13559 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-51977) 1048576, degreeTerms% "13559 1;13564 -1;22999 -1;23971 -1;29199 -1;33953 -1;31455 -1;34046 -1;39009 -1;40039 -1;29387 -1;34073 -1;35954 -1;40066 -1;39481 -1;40631 -1;44380 -1;44619 -1;38351 -1;44918 -1;41068 -1;45328 -1;45149 -1;45429 -1;45672 -1;46224 -1;41200 -1;45442 -1;42196 -1;46253 -1;46380 -1;46441 -1;46500 -1;46564 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13564 B15744.0;22999 B15744.70;23971 B15744.63;29199 B15744.3;33953 B15744.4;31455 B15744.35;34046 B15744.36;39009 B15744.7;40039 B15744.8;29387 B15744.51;34073 B15744.52;35954 B15744.11;40066 B15744.12;39481 B15744.39;40631 B15744.40;44380 B15744.15;44619 B15744.16;38351 B15744.59;44918 B15744.60;41068 B15744.19;45328 B15744.20;45149 B15744.71;45429 B15744.83;45672 B15744.23;46224 B15744.84;41200 B15744.55;45442 B15744.65;42196 B15744.27;46253 B15744.28;46380 B15744.81;46441 B15744.48;46500 B15744.31;46564 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13559 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2321289) 33554432, degreeTerms% "13559 1;13563 -1;25721 -1;29157 -1;29199 -1;33953 -1;29808 -1;35933 -1;39009 -1;40039 -1;29800 -1;38975 -1;35954 -1;40066 -1;40939 -1;44358 -1;44380 -1;44619 -1;29855 -1;41054 -1;41068 -1;45328 -1;36202 -1;42205 -1;45672 -1;46224 -1;36199 -1;45664 -1;42196 -1;46253 -1;42267 -1;46503 -1;46500 -1;46564 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13563 B15744.0;25721 B15744.1;29157 B15744.2;29199 B15744.3;33953 B15744.4;29808 B15744.5;35933 B15744.6;39009 B15744.7;40039 B15744.8;29800 B15744.9;38975 B15744.10;35954 B15744.11;40066 B15744.12;40939 B15744.76;44358 B15744.14;44380 B15744.15;44619 B15744.16;29855 B15744.77;41054 B15744.18;41068 B15744.19;45328 B15744.20;36202 B15744.21;42205 B15744.22;45672 B15744.23;46224 B15744.84;36199 B15744.25;45664 B15744.26;42196 B15744.27;46253 B15744.28;42267 B15744.78;46503 B15744.85;46500 B15744.31;46564 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13559 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-795407) 33554432, degreeTerms% "13559 1;13562 -1;26184 -1;29363 -1;31455 -1;34046 -1;29808 -1;35933 -1;39009 -1;40039 -1;37056 -1;39443 -1;39481 -1;40631 -1;40939 -1;44358 -1;44380 -1;44619 -1;33394 -1;41223 -1;45149 -1;45429 -1;36202 -1;42205 -1;45672 -1;46224 -1;41916 -1;46386 -1;46380 -1;46441 -1;42267 -1;46503 -1;46500 -1;46564 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13562 B15744.0;26184 B15744.33;29363 B15744.34;31455 B15744.35;34046 B15744.36;29808 B15744.5;35933 B15744.6;39009 B15744.7;40039 B15744.8;37056 B15744.79;39443 B15744.38;39481 B15744.39;40631 B15744.40;40939 B15744.76;44358 B15744.14;44380 B15744.15;44619 B15744.16;33394 B15744.41;41223 B15744.42;45149 B15744.71;45429 B15744.83;36202 B15744.21;42205 B15744.22;45672 B15744.23;46224 B15744.84;41916 B15744.86;46386 B15744.88;46380 B15744.81;46441 B15744.48;42267 B15744.78;46503 B15744.85;46500 B15744.31;46564 B15744.32"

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

end EN.Certificate.ReplayDegreeRows.Rows15808
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15824

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13559 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-5903789) 67108864, degreeTerms% "13559 1;13561 -1;26172 -1;31412 -1;29387 -1;34073 -1;29800 -1;38975 -1;35954 -1;40066 -1;37056 -1;39443 -1;39481 -1;40631 -1;40939 -1;44358 -1;44380 -1;44619 -1;33386 -1;45130 -1;41200 -1;45442 -1;36199 -1;45664 -1;42196 -1;46253 -1;41916 -1;46386 -1;46380 -1;46441 -1;42267 -1;46503 -1;46500 -1;46564 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13561 B15744.0;26172 B15744.49;31412 B15744.50;29387 B15744.51;34073 B15744.52;29800 B15744.9;38975 B15744.10;35954 B15744.11;40066 B15744.12;37056 B15744.79;39443 B15744.38;39481 B15744.39;40631 B15744.40;40939 B15744.76;44358 B15744.14;44380 B15744.15;44619 B15744.16;33386 B15744.53;45130 B15744.54;41200 B15744.55;45442 B15744.65;36199 B15744.25;45664 B15744.26;42196 B15744.27;46253 B15744.28;41916 B15744.86;46386 B15744.88;46380 B15744.81;46441 B15744.48;42267 B15744.78;46503 B15744.85;46500 B15744.31;46564 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13559 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-711917) 16777216, degreeTerms% "13559 1;13560 -1;27011 -1;38316 -1;38351 -1;44918 -1;29855 -1;41054 -1;41068 -1;45328 -1;33394 -1;41223 -1;45149 -1;45429 -1;36202 -1;42205 -1;45672 -1;46224 -1;33386 -1;45130 -1;41200 -1;45442 -1;36199 -1;45664 -1;42196 -1;46253 -1;41916 -1;46386 -1;46380 -1;46441 -1;42267 -1;46503 -1;46500 -1;46564 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13560 B15744.0;27011 B15744.75;38316 B15744.58;38351 B15744.59;44918 B15744.60;29855 B15744.77;41054 B15744.18;41068 B15744.19;45328 B15744.20;33394 B15744.41;41223 B15744.42;45149 B15744.71;45429 B15744.83;36202 B15744.21;42205 B15744.22;45672 B15744.23;46224 B15744.84;33386 B15744.53;45130 B15744.54;41200 B15744.55;45442 B15744.65;36199 B15744.25;45664 B15744.26;42196 B15744.27;46253 B15744.28;41916 B15744.86;46386 B15744.88;46380 B15744.81;46441 B15744.48;42267 B15744.78;46503 B15744.85;46500 B15744.31;46564 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13566 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-107851) 16777216, degreeTerms% "13566 1;13572 -1;22974 -1;23972 -1;29158 -1;33962 -1;29368 -1;34059 -1;35918 -1;40040 -1;31428 -1;34089 -1;38987 -1;40074 -1;39469 -1;40645 -1;44361 -1;44620 -1;38287 -1;44893 -1;41042 -1;45329 -1;41236 -1;45420 -1;42208 -1;46213 -1;45150 -1;45450 -1;45682 -1;46254 -1;46388 -1;46442 -1;46504 -1;46565 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13572 B15744.0;22974 B15744.62;23972 B15744.63;29158 B15744.2;33962 B15744.4;29368 B15744.34;34059 B15744.36;35918 B15744.6;40040 B15744.8;31428 B15744.50;34089 B15744.52;38987 B15744.10;40074 B15744.12;39469 B15744.38;40645 B15744.40;44361 B15744.14;44620 B15744.16;38287 B15744.58;44893 B15744.60;41042 B15744.18;45329 B15744.20;41236 B15744.42;45420 B15744.44;42208 B15744.22;46213 B15744.24;45150 B15744.54;45450 B15744.56;45682 B15744.26;46254 B15744.69;46388 B15744.46;46442 B15744.48;46504 B15744.85;46565 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13566 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-344205) 67108864, degreeTerms% "13566 1;13571 -1;23000 -1;23972 -1;29200 -1;33962 -1;31470 -1;34059 -1;39011 -1;40040 -1;29410 -1;34089 -1;35959 -1;40074 -1;39493 -1;40645 -1;44382 -1;44620 -1;38325 -1;44893 -1;41060 -1;45329 -1;45158 -1;45420 -1;45675 -1;46213 -1;41261 -1;45450 -1;42222 -1;46254 -1;46393 -1;46442 -1;46507 -1;46565 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13571 B15744.0;23000 B15744.70;23972 B15744.63;29200 B15744.3;33962 B15744.4;31470 B15744.35;34059 B15744.36;39011 B15744.7;40040 B15744.8;29410 B15744.51;34089 B15744.52;35959 B15744.11;40074 B15744.12;39493 B15744.39;40645 B15744.40;44382 B15744.15;44620 B15744.16;38325 B15744.59;44893 B15744.60;41060 B15744.19;45329 B15744.20;45158 B15744.43;45420 B15744.44;45675 B15744.23;46213 B15744.24;41261 B15744.55;45450 B15744.56;42222 B15744.27;46254 B15744.69;46393 B15744.81;46442 B15744.48;46507 B15744.87;46565 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13566 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-265843) 4194304, degreeTerms% "13566 1;13570 -1;25722 -1;29158 -1;29200 -1;33962 -1;29814 -1;35918 -1;39011 -1;40040 -1;29819 -1;38987 -1;35959 -1;40074 -1;40952 -1;44361 -1;44382 -1;44620 -1;29845 -1;41042 -1;41060 -1;45329 -1;36209 -1;42208 -1;45675 -1;46213 -1;36212 -1;45682 -1;42222 -1;46254 -1;42258 -1;46504 -1;46507 -1;46565 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13570 B15744.0;25722 B15744.1;29158 B15744.2;29200 B15744.3;33962 B15744.4;29814 B15744.5;35918 B15744.6;39011 B15744.7;40040 B15744.8;29819 B15744.9;38987 B15744.10;35959 B15744.11;40074 B15744.12;40952 B15744.13;44361 B15744.14;44382 B15744.15;44620 B15744.16;29845 B15744.17;41042 B15744.18;41060 B15744.19;45329 B15744.20;36209 B15744.21;42208 B15744.22;45675 B15744.23;46213 B15744.24;36212 B15744.25;45682 B15744.26;42222 B15744.27;46254 B15744.69;42258 B15744.29;46504 B15744.85;46507 B15744.87;46565 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13566 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-749627) 16777216, degreeTerms% "13566 1;13569 -1;26201 -1;29368 -1;31470 -1;34059 -1;29814 -1;35918 -1;39011 -1;40040 -1;37089 -1;39469 -1;39493 -1;40645 -1;40952 -1;44361 -1;44382 -1;44620 -1;33412 -1;41236 -1;45158 -1;45420 -1;36209 -1;42208 -1;45675 -1;46213 -1;41907 -1;46388 -1;46393 -1;46442 -1;42258 -1;46504 -1;46507 -1;46565 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13569 B15744.0;26201 B15744.33;29368 B15744.34;31470 B15744.35;34059 B15744.36;29814 B15744.5;35918 B15744.6;39011 B15744.7;40040 B15744.8;37089 B15744.37;39469 B15744.38;39493 B15744.39;40645 B15744.40;40952 B15744.13;44361 B15744.14;44382 B15744.15;44620 B15744.16;33412 B15744.41;41236 B15744.42;45158 B15744.43;45420 B15744.44;36209 B15744.21;42208 B15744.22;45675 B15744.23;46213 B15744.24;41907 B15744.45;46388 B15744.46;46393 B15744.81;46442 B15744.48;42258 B15744.29;46504 B15744.85;46507 B15744.87;46565 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13566 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1171465) 33554432, degreeTerms% "13566 1;13568 -1;26215 -1;31428 -1;29410 -1;34089 -1;29819 -1;38987 -1;35959 -1;40074 -1;37089 -1;39469 -1;39493 -1;40645 -1;40952 -1;44361 -1;44382 -1;44620 -1;33419 -1;45150 -1;41261 -1;45450 -1;36212 -1;45682 -1;42222 -1;46254 -1;41907 -1;46388 -1;46393 -1;46442 -1;42258 -1;46504 -1;46507 -1;46565 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13568 B15744.0;26215 B15744.49;31428 B15744.50;29410 B15744.51;34089 B15744.52;29819 B15744.9;38987 B15744.10;35959 B15744.11;40074 B15744.12;37089 B15744.37;39469 B15744.38;39493 B15744.39;40645 B15744.40;40952 B15744.13;44361 B15744.14;44382 B15744.15;44620 B15744.16;33419 B15744.53;45150 B15744.54;41261 B15744.55;45450 B15744.56;36212 B15744.25;45682 B15744.26;42222 B15744.27;46254 B15744.69;41907 B15744.45;46388 B15744.46;46393 B15744.81;46442 B15744.48;42258 B15744.29;46504 B15744.85;46507 B15744.87;46565 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13566 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-37605) 1048576, degreeTerms% "13566 1;13567 -1;26983 -1;38287 -1;38325 -1;44893 -1;29845 -1;41042 -1;41060 -1;45329 -1;33412 -1;41236 -1;45158 -1;45420 -1;36209 -1;42208 -1;45675 -1;46213 -1;33419 -1;45150 -1;41261 -1;45450 -1;36212 -1;45682 -1;42222 -1;46254 -1;41907 -1;46388 -1;46393 -1;46442 -1;42258 -1;46504 -1;46507 -1;46565 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13567 B15744.0;26983 B15744.57;38287 B15744.58;38325 B15744.59;44893 B15744.60;29845 B15744.17;41042 B15744.18;41060 B15744.19;45329 B15744.20;33412 B15744.41;41236 B15744.42;45158 B15744.43;45420 B15744.44;36209 B15744.21;42208 B15744.22;45675 B15744.23;46213 B15744.24;33419 B15744.53;45150 B15744.54;41261 B15744.55;45450 B15744.56;36212 B15744.25;45682 B15744.26;42222 B15744.27;46254 B15744.69;41907 B15744.45;46388 B15744.46;46393 B15744.81;46442 B15744.48;42258 B15744.29;46504 B15744.85;46507 B15744.87;46565 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13573 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (314863) 67108864, degreeTerms% "13573 1;13577 -1;22978 -1;23974 -1;29165 -1;33963 -1;29375 -1;34063 -2;35925 -1;40044 -2;31435 -1;38990 -1;39472 -1;40646 -1;44364 -1;44621 -1;38291 -1;44897 -1;41045 -1;45330 -1;41241 -1;45429 -2;42212 -1;46224 -2;45151 -1;45677 -1;46392 -1;46443 -1;46506 -1;46566 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13577 B15744.61;22978 B15744.62;23974 B15744.63;29165 B15744.2;33963 B15744.4;29375 B15744.34;34063 B15744.36;35925 B15744.6;40044 B15744.8;31435 B15744.50;34063 B15744.52;38990 B15744.10;40044 B15744.12;39472 B15744.38;40646 B15744.40;44364 B15744.14;44621 B15744.16;38291 B15744.58;44897 B15744.60;41045 B15744.18;45330 B15744.20;41241 B15744.42;45429 B15744.44;42212 B15744.22;46224 B15744.24;45151 B15744.54;45429 B15744.65;45677 B15744.26;46224 B15744.28;46392 B15744.46;46443 B15744.48;46506 B15744.85;46566 B15744.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13573 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (314863) 67108864, degreeTerms% "13573 1;13577 -1;22978 -1;23974 -1;29165 -1;33963 -1;31435 -1;34063 -2;38990 -1;40044 -2;29375 -1;35925 -1;39472 -1;40646 -1;44364 -1;44621 -1;38291 -1;44897 -1;41045 -1;45330 -1;45151 -1;45429 -2;45677 -1;46224 -2;41241 -1;42212 -1;46392 -1;46443 -1;46506 -1;46566 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13577 B15744.61;22978 B15744.62;23974 B15744.63;29165 B15744.2;33963 B15744.4;29375 B15744.34;34063 B15744.36;35925 B15744.6;40044 B15744.8;31435 B15744.50;34063 B15744.52;38990 B15744.10;40044 B15744.12;39472 B15744.38;40646 B15744.40;44364 B15744.14;44621 B15744.16;38291 B15744.58;44897 B15744.60;41045 B15744.18;45330 B15744.20;41241 B15744.42;45429 B15744.44;42212 B15744.22;46224 B15744.24;45151 B15744.54;45429 B15744.65;45677 B15744.26;46224 B15744.28;46392 B15744.46;46443 B15744.48;46506 B15744.85;46566 B15744.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13573 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-6489601) 67108864, degreeTerms% "13573 1;13576 -1;25723 -1;29165 -2;33963 -1;29816 -2;35925 -2;38990 -2;40044 -2;40953 -1;44364 -2;44621 -1;29846 -1;41045 -2;45330 -1;36210 -2;42212 -2;45677 -2;46224 -2;42259 -1;46506 -2;46566 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13576 B15744.0;25723 B15744.1;29165 B15744.2;29165 B15744.3;33963 B15744.4;29816 B15744.5;35925 B15744.6;38990 B15744.7;40044 B15744.8;29816 B15744.9;38990 B15744.10;35925 B15744.11;40044 B15744.12;40953 B15744.13;44364 B15744.14;44364 B15744.15;44621 B15744.16;29846 B15744.17;41045 B15744.18;41045 B15744.19;45330 B15744.20;36210 B15744.21;42212 B15744.22;45677 B15744.23;46224 B15744.24;36210 B15744.25;45677 B15744.26;42212 B15744.27;46224 B15744.28;42259 B15744.29;46506 B15744.85;46506 B15744.87;46566 B15744.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13573 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (144943) 16777216, degreeTerms% "13573 1;13575 -1;26205 -1;29375 -1;31435 -1;34063 -1;29816 -1;35925 -1;38990 -1;40044 -1;37090 -1;39472 -2;40646 -1;40953 -1;44364 -2;44621 -1;33413 -1;41241 -1;45151 -1;45429 -1;36210 -1;42212 -1;45677 -1;46224 -1;41908 -1;46392 -2;46443 -1;42259 -1;46506 -2;46566 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13575 B15744.61;26205 B15744.33;29375 B15744.34;31435 B15744.35;34063 B15744.36;29816 B15744.5;35925 B15744.6;38990 B15744.7;40044 B15744.8;37090 B15744.37;39472 B15744.38;39472 B15744.39;40646 B15744.40;40953 B15744.13;44364 B15744.14;44364 B15744.15;44621 B15744.16;33413 B15744.41;41241 B15744.42;45151 B15744.71;45429 B15744.44;36210 B15744.21;42212 B15744.22;45677 B15744.23;46224 B15744.24;41908 B15744.86;46392 B15744.46;46392 B15744.72;46443 B15744.48;42259 B15744.29;46506 B15744.85;46506 B15744.87;46566 B15744.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13573 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (144943) 16777216, degreeTerms% "13573 1;13575 -1;26205 -1;31435 -1;29375 -1;34063 -1;29816 -1;38990 -1;35925 -1;40044 -1;37090 -1;39472 -2;40646 -1;40953 -1;44364 -2;44621 -1;33413 -1;45151 -1;41241 -1;45429 -1;36210 -1;45677 -1;42212 -1;46224 -1;41908 -1;46392 -2;46443 -1;42259 -1;46506 -2;46566 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13575 B15744.61;26205 B15744.33;29375 B15744.34;31435 B15744.35;34063 B15744.36;29816 B15744.5;35925 B15744.6;38990 B15744.7;40044 B15744.8;37090 B15744.37;39472 B15744.38;39472 B15744.39;40646 B15744.40;40953 B15744.13;44364 B15744.14;44364 B15744.15;44621 B15744.16;33413 B15744.41;41241 B15744.42;45151 B15744.71;45429 B15744.44;36210 B15744.21;42212 B15744.22;45677 B15744.23;46224 B15744.24;41908 B15744.86;46392 B15744.46;46392 B15744.72;46443 B15744.48;42259 B15744.29;46506 B15744.85;46506 B15744.87;46566 B15744.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13573 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (17793) 4194304, degreeTerms% "13573 1;13574 -1;26984 -1;38291 -2;44897 -1;29846 -1;41045 -2;45330 -1;33413 -2;41241 -2;45151 -2;45429 -2;36210 -2;42212 -2;45677 -2;46224 -2;41908 -1;46392 -2;46443 -1;42259 -1;46506 -2;46566 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13574 B15744.0;26984 B15744.57;38291 B15744.58;38291 B15744.59;44897 B15744.60;29846 B15744.17;41045 B15744.18;41045 B15744.19;45330 B15744.20;33413 B15744.41;41241 B15744.42;45151 B15744.71;45429 B15744.44;36210 B15744.21;42212 B15744.22;45677 B15744.23;46224 B15744.24;33413 B15744.53;45151 B15744.54;41241 B15744.55;45429 B15744.65;36210 B15744.25;45677 B15744.26;42212 B15744.27;46224 B15744.28;41908 B15744.86;46392 B15744.46;46392 B15744.72;46443 B15744.48;42259 B15744.29;46506 B15744.85;46506 B15744.87;46566 B15744.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13578 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1488485) 67108864, degreeTerms% "13578 1;13584 -1;22979 -1;23976 -1;29161 -1;33964 -1;29371 -1;34064 -1;35920 -1;40045 -1;31436 -1;34093 -1;38992 -1;40077 -1;39474 -1;40648 -1;44365 -1;44623 -1;38293 -1;44902 -1;41008 -1;45333 -1;41191 -1;45422 -1;42140 -1;46215 -1;45156 -1;45453 -1;45660 -1;46251 -1;46368 -1;46444 -1;46460 -1;46567 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13584 B15744.0;22979 B15744.62;23976 B15744.63;29161 B15744.2;33964 B15744.4;29371 B15744.34;34064 B15744.36;35920 B15744.6;40045 B15744.8;31436 B15744.50;34093 B15744.52;38992 B15744.10;40077 B15744.12;39474 B15744.38;40648 B15744.40;44365 B15744.14;44623 B15744.16;38293 B15744.58;44902 B15744.60;41008 B15744.18;45333 B15744.20;41191 B15744.42;45422 B15744.44;42140 B15744.22;46215 B15744.24;45156 B15744.54;45453 B15744.56;45660 B15744.26;46251 B15744.28;46368 B15744.88;46444 B15744.48;46460 B15744.30;46567 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13578 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-32477) 2097152, degreeTerms% "13578 1;13583 -1;23002 -1;23976 -1;29191 -1;33964 -1;31450 -1;34064 -1;39012 -1;40045 -1;29411 -1;34093 -1;35952 -1;40077 -1;39497 -1;40648 -1;44384 -1;44623 -1;38329 -1;44902 -1;41030 -1;45333 -1;45133 -1;45422 -1;45631 -1;46215 -1;41259 -1;45453 -1;42186 -1;46251 -1;46385 -1;46444 -1;46489 -1;46567 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13583 B15744.0;23002 B15744.70;23976 B15744.63;29191 B15744.3;33964 B15744.4;31450 B15744.35;34064 B15744.36;39012 B15744.7;40045 B15744.8;29411 B15744.51;34093 B15744.52;35952 B15744.11;40077 B15744.12;39497 B15744.39;40648 B15744.40;44384 B15744.15;44623 B15744.16;38329 B15744.59;44902 B15744.60;41030 B15744.19;45333 B15744.20;45133 B15744.43;45422 B15744.44;45631 B15744.23;46215 B15744.24;41259 B15744.55;45453 B15744.56;42186 B15744.27;46251 B15744.28;46385 B15744.47;46444 B15744.48;46489 B15744.31;46567 B15744.32"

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

end EN.Certificate.ReplayDegreeRows.Rows15824
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15840

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13578 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-914137) 67108864, degreeTerms% "13578 1;13582 -1;25709 -1;29161 -1;29191 -1;33964 -1;29762 -1;35920 -1;39012 -1;40045 -1;29791 -1;38992 -1;35952 -1;40077 -1;40921 -1;44365 -1;44384 -1;44623 -1;29825 -1;41008 -1;41030 -1;45333 -1;36171 -1;42140 -1;45631 -1;46215 -1;36187 -1;45660 -1;42186 -1;46251 -1;42229 -1;46460 -1;46489 -1;46567 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13582 B15744.0;25709 B15744.1;29161 B15744.2;29191 B15744.3;33964 B15744.4;29762 B15744.5;35920 B15744.6;39012 B15744.7;40045 B15744.8;29791 B15744.9;38992 B15744.10;35952 B15744.11;40077 B15744.12;40921 B15744.13;44365 B15744.14;44384 B15744.15;44623 B15744.16;29825 B15744.17;41008 B15744.18;41030 B15744.19;45333 B15744.20;36171 B15744.21;42140 B15744.22;45631 B15744.23;46215 B15744.24;36187 B15744.25;45660 B15744.26;42186 B15744.27;46251 B15744.28;42229 B15744.29;46460 B15744.30;46489 B15744.31;46567 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13578 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1268177) 67108864, degreeTerms% "13578 1;13581 -1;26166 -1;29371 -1;31450 -1;34064 -1;29762 -1;35920 -1;39012 -1;40045 -1;37076 -1;39474 -1;39497 -1;40648 -1;40921 -1;44365 -1;44384 -1;44623 -1;33378 -1;41191 -1;45133 -1;45422 -1;36171 -1;42140 -1;45631 -1;46215 -1;41909 -1;46368 -1;46385 -1;46444 -1;42229 -1;46460 -1;46489 -1;46567 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13581 B15744.0;26166 B15744.33;29371 B15744.34;31450 B15744.35;34064 B15744.36;29762 B15744.5;35920 B15744.6;39012 B15744.7;40045 B15744.8;37076 B15744.37;39474 B15744.38;39497 B15744.39;40648 B15744.40;40921 B15744.13;44365 B15744.14;44384 B15744.15;44623 B15744.16;33378 B15744.41;41191 B15744.42;45133 B15744.43;45422 B15744.44;36171 B15744.21;42140 B15744.22;45631 B15744.23;46215 B15744.24;41909 B15744.45;46368 B15744.88;46385 B15744.47;46444 B15744.48;42229 B15744.29;46460 B15744.30;46489 B15744.31;46567 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13578 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1973249) 67108864, degreeTerms% "13578 1;13580 -1;26214 -1;31436 -1;29411 -1;34093 -1;29791 -1;38992 -1;35952 -1;40077 -1;37076 -1;39474 -1;39497 -1;40648 -1;40921 -1;44365 -1;44384 -1;44623 -1;33422 -1;45156 -1;41259 -1;45453 -1;36187 -1;45660 -1;42186 -1;46251 -1;41909 -1;46368 -1;46385 -1;46444 -1;42229 -1;46460 -1;46489 -1;46567 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13580 B15744.0;26214 B15744.49;31436 B15744.50;29411 B15744.51;34093 B15744.52;29791 B15744.9;38992 B15744.10;35952 B15744.11;40077 B15744.12;37076 B15744.37;39474 B15744.38;39497 B15744.39;40648 B15744.40;40921 B15744.13;44365 B15744.14;44384 B15744.15;44623 B15744.16;33422 B15744.53;45156 B15744.54;41259 B15744.55;45453 B15744.56;36187 B15744.25;45660 B15744.26;42186 B15744.27;46251 B15744.28;41909 B15744.45;46368 B15744.88;46385 B15744.47;46444 B15744.48;42229 B15744.29;46460 B15744.30;46489 B15744.31;46567 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13578 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-619303) 33554432, degreeTerms% "13578 1;13579 -1;26986 -1;38293 -1;38329 -1;44902 -1;29825 -1;41008 -1;41030 -1;45333 -1;33378 -1;41191 -1;45133 -1;45422 -1;36171 -1;42140 -1;45631 -1;46215 -1;33422 -1;45156 -1;41259 -1;45453 -1;36187 -1;45660 -1;42186 -1;46251 -1;41909 -1;46368 -1;46385 -1;46444 -1;42229 -1;46460 -1;46489 -1;46567 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13579 B15744.0;26986 B15744.57;38293 B15744.58;38329 B15744.59;44902 B15744.60;29825 B15744.17;41008 B15744.18;41030 B15744.19;45333 B15744.20;33378 B15744.41;41191 B15744.42;45133 B15744.43;45422 B15744.44;36171 B15744.21;42140 B15744.22;45631 B15744.23;46215 B15744.24;33422 B15744.53;45156 B15744.54;41259 B15744.55;45453 B15744.56;36187 B15744.25;45660 B15744.26;42186 B15744.27;46251 B15744.28;41909 B15744.45;46368 B15744.88;46385 B15744.47;46444 B15744.48;42229 B15744.29;46460 B15744.30;46489 B15744.31;46567 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13585 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-967221) 33554432, degreeTerms% "13585 1;13591 -1;22980 -1;23977 -1;29162 -1;33965 -1;29376 -1;34067 -1;35922 -1;40047 -1;31430 -1;34090 -1;38991 -1;40075 -1;39476 -1;40649 -1;44366 -1;44624 -1;38295 -1;44903 -1;41027 -1;45334 -1;41240 -1;45427 -1;42182 -1;46218 -1;45137 -1;45438 -1;45633 -1;46234 -1;46384 -1;46445 -1;46488 -1;46568 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13591 B15744.0;22980 B15744.62;23977 B15744.63;29162 B15744.2;33965 B15744.4;29376 B15744.34;34067 B15744.36;35922 B15744.6;40047 B15744.8;31430 B15744.50;34090 B15744.52;38991 B15744.10;40075 B15744.12;39476 B15744.38;40649 B15744.40;44366 B15744.14;44624 B15744.16;38295 B15744.58;44903 B15744.60;41027 B15744.18;45334 B15744.20;41240 B15744.42;45427 B15744.44;42182 B15744.22;46218 B15744.24;45137 B15744.64;45438 B15744.65;45633 B15744.26;46234 B15744.28;46384 B15744.66;46445 B15744.48;46488 B15744.30;46568 B15744.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13585 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-93491) 4194304, degreeTerms% "13585 1;13590 -1;23001 -1;23977 -1;29186 -1;33965 -1;31471 -1;34067 -1;39013 -1;40047 -1;29396 -1;34090 -1;35941 -1;40075 -1;39495 -1;40649 -1;44383 -1;44624 -1;38327 -1;44903 -1;41011 -1;45334 -1;45161 -1;45427 -1;45658 -1;46218 -1;41196 -1;45438 -1;42144 -1;46234 -1;46369 -1;46445 -1;46461 -1;46568 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13590 B15744.0;23001 B15744.70;23977 B15744.63;29186 B15744.3;33965 B15744.4;31471 B15744.35;34067 B15744.36;39013 B15744.7;40047 B15744.8;29396 B15744.51;34090 B15744.52;35941 B15744.11;40075 B15744.12;39495 B15744.39;40649 B15744.40;44383 B15744.15;44624 B15744.16;38327 B15744.59;44903 B15744.60;41011 B15744.19;45334 B15744.20;45161 B15744.43;45427 B15744.44;45658 B15744.23;46218 B15744.24;41196 B15744.55;45438 B15744.65;42144 B15744.27;46234 B15744.28;46369 B15744.81;46445 B15744.48;46461 B15744.31;46568 B15744.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13585 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1374569) 67108864, degreeTerms% "13585 1;13589 -1;25711 -1;29162 -1;29186 -1;33965 -1;29789 -1;35922 -1;39013 -1;40047 -1;29764 -1;38991 -1;35941 -1;40075 -1;40922 -1;44366 -1;44383 -1;44624 -1;29826 -1;41027 -1;41011 -1;45334 -1;36186 -1;42182 -1;45658 -1;46218 -1;36172 -1;45633 -1;42144 -1;46234 -1;42230 -1;46488 -1;46461 -1;46568 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13589 B15744.0;25711 B15744.89;29162 B15744.2;29186 B15744.3;33965 B15744.4;29789 B15744.5;35922 B15744.6;39013 B15744.7;40047 B15744.8;29764 B15744.9;38991 B15744.10;35941 B15744.11;40075 B15744.12;40922 B15744.76;44366 B15744.14;44383 B15744.15;44624 B15744.16;29826 B15744.77;41027 B15744.18;41011 B15744.19;45334 B15744.20;36186 B15744.21;42182 B15744.22;45658 B15744.23;46218 B15744.24;36172 B15744.25;45633 B15744.26;42144 B15744.27;46234 B15744.28;42230 B15744.78;46488 B15744.30;46461 B15744.31;46568 B15744.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13585 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-307279) 16777216, degreeTerms% "13585 1;13588 -1;26204 -1;29376 -1;31471 -1;34067 -1;29789 -1;35922 -1;39013 -1;40047 -1;37078 -1;39476 -1;39495 -1;40649 -1;40922 -1;44366 -1;44383 -1;44624 -1;33416 -1;41240 -1;45161 -1;45427 -1;36186 -1;42182 -1;45658 -1;46218 -1;41911 -1;46384 -1;46369 -1;46445 -1;42230 -1;46488 -1;46461 -1;46568 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13588 B15744.0;26204 B15744.33;29376 B15744.34;31471 B15744.35;34067 B15744.36;29789 B15744.5;35922 B15744.6;39013 B15744.7;40047 B15744.8;37078 B15744.79;39476 B15744.38;39495 B15744.39;40649 B15744.40;40922 B15744.76;44366 B15744.14;44383 B15744.15;44624 B15744.16;33416 B15744.41;41240 B15744.42;45161 B15744.43;45427 B15744.44;36186 B15744.21;42182 B15744.22;45658 B15744.23;46218 B15744.24;41911 B15744.45;46384 B15744.66;46369 B15744.81;46445 B15744.48;42230 B15744.78;46488 B15744.30;46461 B15744.31;46568 B15744.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13585 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-5097) 2097152, degreeTerms% "13585 1;13587 -1;26170 -1;31430 -1;29396 -1;34090 -1;29764 -1;38991 -1;35941 -1;40075 -1;37078 -1;39476 -1;39495 -1;40649 -1;40922 -1;44366 -1;44383 -1;44624 -1;33379 -1;45137 -1;41196 -1;45438 -1;36172 -1;45633 -1;42144 -1;46234 -1;41911 -1;46384 -1;46369 -1;46445 -1;42230 -1;46488 -1;46461 -1;46568 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13587 B15744.0;26170 B15744.49;31430 B15744.50;29396 B15744.51;34090 B15744.52;29764 B15744.9;38991 B15744.10;35941 B15744.11;40075 B15744.12;37078 B15744.79;39476 B15744.38;39495 B15744.39;40649 B15744.40;40922 B15744.76;44366 B15744.14;44383 B15744.15;44624 B15744.16;33379 B15744.53;45137 B15744.64;41196 B15744.55;45438 B15744.65;36172 B15744.25;45633 B15744.26;42144 B15744.27;46234 B15744.28;41911 B15744.45;46384 B15744.66;46369 B15744.81;46445 B15744.48;42230 B15744.78;46488 B15744.30;46461 B15744.31;46568 B15744.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13585 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1293837) 67108864, degreeTerms% "13585 1;13586 -1;26987 -1;38295 -1;38327 -1;44903 -1;29826 -1;41027 -1;41011 -1;45334 -1;33416 -1;41240 -1;45161 -1;45427 -1;36186 -1;42182 -1;45658 -1;46218 -1;33379 -1;45137 -1;41196 -1;45438 -1;36172 -1;45633 -1;42144 -1;46234 -1;41911 -1;46384 -1;46369 -1;46445 -1;42230 -1;46488 -1;46461 -1;46568 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13586 B15744.0;26987 B15744.57;38295 B15744.58;38327 B15744.59;44903 B15744.60;29826 B15744.77;41027 B15744.18;41011 B15744.19;45334 B15744.20;33416 B15744.41;41240 B15744.42;45161 B15744.43;45427 B15744.44;36186 B15744.21;42182 B15744.22;45658 B15744.23;46218 B15744.24;33379 B15744.53;45137 B15744.64;41196 B15744.55;45438 B15744.65;36172 B15744.25;45633 B15744.26;42144 B15744.27;46234 B15744.28;41911 B15744.45;46384 B15744.66;46369 B15744.81;46445 B15744.48;42230 B15744.78;46488 B15744.30;46461 B15744.31;46568 B15744.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13592 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1336127) 33554432, degreeTerms% "13592 1;13598 -1;22981 -1;23978 -1;29166 -1;33967 -1;29372 -1;34065 -1;35924 -1;40049 -1;31431 -1;34091 -1;38994 -1;40079 -1;39473 -1;40647 -1;44367 -1;44625 -1;38297 -1;44904 -1;41048 -1;45335 -1;41221 -1;45425 -1;42203 -1;46221 -1;45142 -1;45452 -1;45673 -1;46255 -1;46383 -1;46446 -1;46501 -1;46569 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13598 B15744.0;22981 B15744.62;23978 B15744.63;29166 B15744.2;33967 B15744.4;29372 B15744.34;34065 B15744.36;35924 B15744.6;40049 B15744.8;31431 B15744.50;34091 B15744.52;38994 B15744.10;40079 B15744.12;39473 B15744.38;40647 B15744.40;44367 B15744.14;44625 B15744.16;38297 B15744.58;44904 B15744.60;41048 B15744.18;45335 B15744.20;41221 B15744.42;45425 B15744.44;42203 B15744.22;46221 B15744.24;45142 B15744.54;45452 B15744.56;45673 B15744.26;46255 B15744.28;46383 B15744.88;46446 B15744.48;46501 B15744.30;46569 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13592 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1339339) 33554432, degreeTerms% "13592 1;13597 -1;23003 -1;23978 -1;29201 -1;33967 -1;31456 -1;34065 -1;39015 -1;40049 -1;29401 -1;34091 -1;35958 -1;40079 -1;39494 -1;40647 -1;44385 -1;44625 -1;38331 -1;44904 -1;41063 -1;45335 -1;45143 -1;45425 -1;45671 -1;46221 -1;41226 -1;45452 -1;42207 -1;46255 -1;46385 -1;46446 -1;46502 -1;46569 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13597 B15744.0;23003 B15744.70;23978 B15744.63;29201 B15744.3;33967 B15744.4;31456 B15744.35;34065 B15744.36;39015 B15744.7;40049 B15744.8;29401 B15744.51;34091 B15744.52;35958 B15744.11;40079 B15744.12;39494 B15744.39;40647 B15744.40;44385 B15744.15;44625 B15744.16;38331 B15744.59;44904 B15744.60;41063 B15744.19;45335 B15744.20;45143 B15744.71;45425 B15744.44;45671 B15744.23;46221 B15744.24;41226 B15744.55;45452 B15744.56;42207 B15744.27;46255 B15744.28;46385 B15744.81;46446 B15744.48;46502 B15744.31;46569 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13592 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1900939) 16777216, degreeTerms% "13592 1;13596 -1;25724 -1;29166 -1;29201 -1;33967 -1;29807 -1;35924 -1;39015 -1;40049 -1;29809 -1;38994 -1;35958 -1;40079 -1;40941 -1;44367 -1;44385 -1;44625 -1;29848 -1;41048 -1;41063 -1;45335 -1;36200 -1;42203 -1;45671 -1;46221 -1;36201 -1;45673 -1;42207 -1;46255 -1;42260 -1;46501 -1;46502 -1;46569 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13596 B15744.0;25724 B15744.1;29166 B15744.2;29201 B15744.3;33967 B15744.4;29807 B15744.5;35924 B15744.6;39015 B15744.7;40049 B15744.8;29809 B15744.9;38994 B15744.10;35958 B15744.11;40079 B15744.12;40941 B15744.13;44367 B15744.14;44385 B15744.15;44625 B15744.16;29848 B15744.17;41048 B15744.18;41063 B15744.19;45335 B15744.20;36200 B15744.21;42203 B15744.22;45671 B15744.23;46221 B15744.24;36201 B15744.25;45673 B15744.26;42207 B15744.27;46255 B15744.28;42260 B15744.29;46501 B15744.30;46502 B15744.31;46569 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13592 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-128573) 2097152, degreeTerms% "13592 1;13595 -1;26183 -1;29372 -1;31456 -1;34065 -1;29807 -1;35924 -1;39015 -1;40049 -1;37060 -1;39473 -1;39494 -1;40647 -1;40941 -1;44367 -1;44385 -1;44625 -1;33388 -1;41221 -1;45143 -1;45425 -1;36200 -1;42203 -1;45671 -1;46221 -1;41909 -1;46383 -1;46385 -1;46446 -1;42260 -1;46501 -1;46502 -1;46569 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13595 B15744.0;26183 B15744.33;29372 B15744.34;31456 B15744.35;34065 B15744.36;29807 B15744.5;35924 B15744.6;39015 B15744.7;40049 B15744.8;37060 B15744.37;39473 B15744.38;39494 B15744.39;40647 B15744.40;40941 B15744.13;44367 B15744.14;44385 B15744.15;44625 B15744.16;33388 B15744.41;41221 B15744.42;45143 B15744.71;45425 B15744.44;36200 B15744.21;42203 B15744.22;45671 B15744.23;46221 B15744.24;41909 B15744.82;46383 B15744.88;46385 B15744.81;46446 B15744.48;42260 B15744.29;46501 B15744.30;46502 B15744.31;46569 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13592 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2228617) 67108864, degreeTerms% "13592 1;13594 -1;26187 -1;31431 -1;29401 -1;34091 -1;29809 -1;38994 -1;35958 -1;40079 -1;37060 -1;39473 -1;39494 -1;40647 -1;40941 -1;44367 -1;44385 -1;44625 -1;33389 -1;45142 -1;41226 -1;45452 -1;36201 -1;45673 -1;42207 -1;46255 -1;41909 -1;46383 -1;46385 -1;46446 -1;42260 -1;46501 -1;46502 -1;46569 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13594 B15744.0;26187 B15744.49;31431 B15744.50;29401 B15744.51;34091 B15744.52;29809 B15744.9;38994 B15744.10;35958 B15744.11;40079 B15744.12;37060 B15744.37;39473 B15744.38;39494 B15744.39;40647 B15744.40;40941 B15744.13;44367 B15744.14;44385 B15744.15;44625 B15744.16;33389 B15744.53;45142 B15744.54;41226 B15744.55;45452 B15744.56;36201 B15744.25;45673 B15744.26;42207 B15744.27;46255 B15744.28;41909 B15744.82;46383 B15744.88;46385 B15744.81;46446 B15744.48;42260 B15744.29;46501 B15744.30;46502 B15744.31;46569 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13592 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (930687) 67108864, degreeTerms% "13592 1;13593 -1;26990 -1;38297 -1;38331 -1;44904 -1;29848 -1;41048 -1;41063 -1;45335 -1;33388 -1;41221 -1;45143 -1;45425 -1;36200 -1;42203 -1;45671 -1;46221 -1;33389 -1;45142 -1;41226 -1;45452 -1;36201 -1;45673 -1;42207 -1;46255 -1;41909 -1;46383 -1;46385 -1;46446 -1;42260 -1;46501 -1;46502 -1;46569 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13593 B15744.0;26990 B15744.57;38297 B15744.58;38331 B15744.59;44904 B15744.60;29848 B15744.17;41048 B15744.18;41063 B15744.19;45335 B15744.20;33388 B15744.41;41221 B15744.42;45143 B15744.71;45425 B15744.44;36200 B15744.21;42203 B15744.22;45671 B15744.23;46221 B15744.24;33389 B15744.53;45142 B15744.54;41226 B15744.55;45452 B15744.56;36201 B15744.25;45673 B15744.26;42207 B15744.27;46255 B15744.28;41909 B15744.82;46383 B15744.88;46385 B15744.81;46446 B15744.48;42260 B15744.29;46501 B15744.30;46502 B15744.31;46569 B15744.32"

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

end EN.Certificate.ReplayDegreeRows.Rows15840
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15856

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13599 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (77565) 67108864, degreeTerms% "13599 1;13605 -1;23004 -1;23979 -1;29182 -1;33968 -1;29392 -1;34094 -1;35936 -1;40080 -1;31472 -1;34103 -1;39022 -1;40089 -1;39504 -1;40652 -1;44387 -1;44629 -1;38338 -1;44922 -1;41004 -1;45343 -1;41186 -1;45431 -1;42132 -1;46225 -1;45169 -1;45454 -1;45655 -1;46247 -1;46364 -1;46447 -1;46451 -1;46570 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13605 B15744.0;23004 B15744.62;23979 B15744.63;29182 B15744.2;33968 B15744.4;29392 B15744.34;34094 B15744.36;35936 B15744.6;40080 B15744.8;31472 B15744.50;34103 B15744.52;39022 B15744.10;40089 B15744.12;39504 B15744.38;40652 B15744.40;44387 B15744.14;44629 B15744.16;38338 B15744.58;44922 B15744.60;41004 B15744.18;45343 B15744.20;41186 B15744.42;45431 B15744.44;42132 B15744.22;46225 B15744.24;45169 B15744.64;45454 B15744.65;45655 B15744.26;46247 B15744.28;46364 B15744.88;46447 B15744.48;46451 B15744.30;46570 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13599 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-140417) 33554432, degreeTerms% "13599 1;13604 -1;23007 -1;23979 -1;29188 -1;33968 -1;31445 -1;34094 -1;39017 -1;40080 -1;29412 -1;34103 -1;35947 -1;40089 -1;39511 -1;40652 -1;44391 -1;44629 -1;38347 -1;44922 -1;41025 -1;45343 -1;45128 -1;45431 -1;45625 -1;46225 -1;41258 -1;45454 -1;42178 -1;46247 -1;46379 -1;46447 -1;46483 -1;46570 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13604 B15744.0;23007 B15744.70;23979 B15744.63;29188 B15744.3;33968 B15744.4;31445 B15744.35;34094 B15744.36;39017 B15744.7;40080 B15744.8;29412 B15744.51;34103 B15744.52;35947 B15744.11;40089 B15744.12;39511 B15744.39;40652 B15744.40;44391 B15744.15;44629 B15744.16;38347 B15744.59;44922 B15744.60;41025 B15744.19;45343 B15744.20;45128 B15744.43;45431 B15744.44;45625 B15744.23;46225 B15744.24;41258 B15744.55;45454 B15744.65;42178 B15744.27;46247 B15744.28;46379 B15744.47;46447 B15744.48;46483 B15744.31;46570 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13599 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-18325) 2097152, degreeTerms% "13599 1;13603 -1;25705 -1;29182 -1;29188 -1;33968 -1;29754 -1;35936 -1;39017 -1;40080 -1;29784 -1;39022 -1;35947 -1;40089 -1;40911 -1;44387 -1;44391 -1;44629 -1;29820 -1;41004 -1;41025 -1;45343 -1;36165 -1;42132 -1;45625 -1;46225 -1;36182 -1;45655 -1;42178 -1;46247 -1;42223 -1;46451 -1;46483 -1;46570 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13603 B15744.0;25705 B15744.1;29182 B15744.2;29188 B15744.3;33968 B15744.4;29754 B15744.5;35936 B15744.6;39017 B15744.7;40080 B15744.8;29784 B15744.9;39022 B15744.10;35947 B15744.11;40089 B15744.12;40911 B15744.13;44387 B15744.14;44391 B15744.15;44629 B15744.16;29820 B15744.17;41004 B15744.18;41025 B15744.19;45343 B15744.20;36165 B15744.21;42132 B15744.22;45625 B15744.23;46225 B15744.24;36182 B15744.25;45655 B15744.26;42178 B15744.27;46247 B15744.28;42223 B15744.29;46451 B15744.30;46483 B15744.31;46570 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13599 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-4253) 2097152, degreeTerms% "13599 1;13602 -1;26161 -1;29392 -1;31445 -1;34094 -1;29754 -1;35936 -1;39017 -1;40080 -1;37071 -1;39504 -1;39511 -1;40652 -1;40911 -1;44387 -1;44391 -1;44629 -1;33374 -1;41186 -1;45128 -1;45431 -1;36165 -1;42132 -1;45625 -1;46225 -1;41914 -1;46364 -1;46379 -1;46447 -1;42223 -1;46451 -1;46483 -1;46570 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13602 B15744.0;26161 B15744.33;29392 B15744.34;31445 B15744.35;34094 B15744.36;29754 B15744.5;35936 B15744.6;39017 B15744.7;40080 B15744.8;37071 B15744.37;39504 B15744.38;39511 B15744.39;40652 B15744.40;40911 B15744.13;44387 B15744.14;44391 B15744.15;44629 B15744.16;33374 B15744.41;41186 B15744.42;45128 B15744.43;45431 B15744.44;36165 B15744.21;42132 B15744.22;45625 B15744.23;46225 B15744.24;41914 B15744.67;46364 B15744.88;46379 B15744.47;46447 B15744.48;42223 B15744.29;46451 B15744.30;46483 B15744.31;46570 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13599 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-212575) 33554432, degreeTerms% "13599 1;13601 -1;26213 -1;31472 -1;29412 -1;34103 -1;29784 -1;39022 -1;35947 -1;40089 -1;37071 -1;39504 -1;39511 -1;40652 -1;40911 -1;44387 -1;44391 -1;44629 -1;33434 -1;45169 -1;41258 -1;45454 -1;36182 -1;45655 -1;42178 -1;46247 -1;41914 -1;46364 -1;46379 -1;46447 -1;42223 -1;46451 -1;46483 -1;46570 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13601 B15744.0;26213 B15744.49;31472 B15744.50;29412 B15744.51;34103 B15744.52;29784 B15744.9;39022 B15744.10;35947 B15744.11;40089 B15744.12;37071 B15744.37;39504 B15744.38;39511 B15744.39;40652 B15744.40;40911 B15744.13;44387 B15744.14;44391 B15744.15;44629 B15744.16;33434 B15744.53;45169 B15744.64;41258 B15744.55;45454 B15744.65;36182 B15744.25;45655 B15744.26;42178 B15744.27;46247 B15744.28;41914 B15744.67;46364 B15744.88;46379 B15744.47;46447 B15744.48;42223 B15744.29;46451 B15744.30;46483 B15744.31;46570 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13599 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-277401) 16777216, degreeTerms% "13599 1;13600 -1;26998 -1;38338 -1;38347 -1;44922 -1;29820 -1;41004 -1;41025 -1;45343 -1;33374 -1;41186 -1;45128 -1;45431 -1;36165 -1;42132 -1;45625 -1;46225 -1;33434 -1;45169 -1;41258 -1;45454 -1;36182 -1;45655 -1;42178 -1;46247 -1;41914 -1;46364 -1;46379 -1;46447 -1;42223 -1;46451 -1;46483 -1;46570 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13600 B15744.0;26998 B15744.57;38338 B15744.58;38347 B15744.59;44922 B15744.60;29820 B15744.17;41004 B15744.18;41025 B15744.19;45343 B15744.20;33374 B15744.41;41186 B15744.42;45128 B15744.43;45431 B15744.44;36165 B15744.21;42132 B15744.22;45625 B15744.23;46225 B15744.24;33434 B15744.53;45169 B15744.64;41258 B15744.55;45454 B15744.65;36182 B15744.25;45655 B15744.26;42178 B15744.27;46247 B15744.28;41914 B15744.67;46364 B15744.88;46379 B15744.47;46447 B15744.48;42223 B15744.29;46451 B15744.30;46483 B15744.31;46570 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13606 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (196603) 16777216, degreeTerms% "13606 1;13610 -1;23005 -1;23980 -1;29183 -1;33969 -1;29397 -1;34097 -2;35938 -1;40082 -2;31451 -1;39018 -1;39506 -1;40654 -1;44388 -1;44630 -1;38340 -1;44923 -1;41006 -1;45344 -1;41195 -1;45436 -2;42136 -1;46228 -2;45136 -1;45628 -1;46366 -1;46448 -1;46454 -1;46571 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13610 B15744.61;23005 B15744.62;23980 B15744.63;29183 B15744.2;33969 B15744.4;29397 B15744.34;34097 B15744.36;35938 B15744.6;40082 B15744.8;31451 B15744.50;34097 B15744.52;39018 B15744.10;40082 B15744.12;39506 B15744.38;40654 B15744.40;44388 B15744.14;44630 B15744.16;38340 B15744.58;44923 B15744.60;41006 B15744.18;45344 B15744.20;41195 B15744.42;45436 B15744.44;42136 B15744.22;46228 B15744.24;45136 B15744.64;45436 B15744.65;45628 B15744.26;46228 B15744.28;46366 B15744.66;46448 B15744.48;46454 B15744.30;46571 B15744.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13606 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (196603) 16777216, degreeTerms% "13606 1;13610 -1;23005 -1;23980 -1;29183 -1;33969 -1;31451 -1;34097 -2;39018 -1;40082 -2;29397 -1;35938 -1;39506 -1;40654 -1;44388 -1;44630 -1;38340 -1;44923 -1;41006 -1;45344 -1;45136 -1;45436 -2;45628 -1;46228 -2;41195 -1;42136 -1;46366 -1;46448 -1;46454 -1;46571 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13610 B15744.61;23005 B15744.62;23980 B15744.63;29183 B15744.2;33969 B15744.4;29397 B15744.34;34097 B15744.36;35938 B15744.6;40082 B15744.8;31451 B15744.50;34097 B15744.52;39018 B15744.10;40082 B15744.12;39506 B15744.38;40654 B15744.40;44388 B15744.14;44630 B15744.16;38340 B15744.58;44923 B15744.60;41006 B15744.18;45344 B15744.20;41195 B15744.42;45436 B15744.44;42136 B15744.22;46228 B15744.24;45136 B15744.64;45436 B15744.65;45628 B15744.26;46228 B15744.28;46366 B15744.66;46448 B15744.48;46454 B15744.30;46571 B15744.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13606 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1042387) 33554432, degreeTerms% "13606 1;13609 -1;25706 -1;29183 -2;33969 -1;29757 -2;35938 -2;39018 -2;40082 -2;40912 -1;44388 -2;44630 -1;29821 -1;41006 -2;45344 -1;36167 -2;42136 -2;45628 -2;46228 -2;42224 -1;46454 -2;46571 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13609 B15744.0;25706 B15744.1;29183 B15744.2;29183 B15744.3;33969 B15744.4;29757 B15744.5;35938 B15744.6;39018 B15744.7;40082 B15744.8;29757 B15744.9;39018 B15744.10;35938 B15744.11;40082 B15744.12;40912 B15744.13;44388 B15744.14;44388 B15744.15;44630 B15744.16;29821 B15744.17;41006 B15744.18;41006 B15744.19;45344 B15744.20;36167 B15744.21;42136 B15744.22;45628 B15744.23;46228 B15744.24;36167 B15744.25;45628 B15744.26;42136 B15744.27;46228 B15744.28;42224 B15744.29;46454 B15744.30;46454 B15744.31;46571 B15744.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13606 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (453577) 33554432, degreeTerms% "13606 1;13608 -1;26169 -1;29397 -1;31451 -1;34097 -1;29757 -1;35938 -1;39018 -1;40082 -1;37073 -1;39506 -2;40654 -1;40912 -1;44388 -2;44630 -1;33382 -1;41195 -1;45136 -1;45436 -1;36167 -1;42136 -1;45628 -1;46228 -1;41915 -1;46366 -2;46448 -1;42224 -1;46454 -2;46571 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13608 B15744.61;26169 B15744.33;29397 B15744.34;31451 B15744.35;34097 B15744.36;29757 B15744.5;35938 B15744.6;39018 B15744.7;40082 B15744.8;37073 B15744.37;39506 B15744.38;39506 B15744.39;40654 B15744.40;40912 B15744.13;44388 B15744.14;44388 B15744.15;44630 B15744.16;33382 B15744.41;41195 B15744.42;45136 B15744.43;45436 B15744.44;36167 B15744.21;42136 B15744.22;45628 B15744.23;46228 B15744.24;41915 B15744.67;46366 B15744.66;46366 B15744.47;46448 B15744.48;42224 B15744.29;46454 B15744.30;46454 B15744.31;46571 B15744.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13606 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (453577) 33554432, degreeTerms% "13606 1;13608 -1;26169 -1;31451 -1;29397 -1;34097 -1;29757 -1;39018 -1;35938 -1;40082 -1;37073 -1;39506 -2;40654 -1;40912 -1;44388 -2;44630 -1;33382 -1;45136 -1;41195 -1;45436 -1;36167 -1;45628 -1;42136 -1;46228 -1;41915 -1;46366 -2;46448 -1;42224 -1;46454 -2;46571 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13608 B15744.61;26169 B15744.33;29397 B15744.34;31451 B15744.35;34097 B15744.36;29757 B15744.5;35938 B15744.6;39018 B15744.7;40082 B15744.8;37073 B15744.37;39506 B15744.38;39506 B15744.39;40654 B15744.40;40912 B15744.13;44388 B15744.14;44388 B15744.15;44630 B15744.16;33382 B15744.41;41195 B15744.42;45136 B15744.43;45436 B15744.44;36167 B15744.21;42136 B15744.22;45628 B15744.23;46228 B15744.24;41915 B15744.67;46366 B15744.66;46366 B15744.47;46448 B15744.48;42224 B15744.29;46454 B15744.30;46454 B15744.31;46571 B15744.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13606 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-100983) 1048576, degreeTerms% "13606 1;13607 -1;26999 -1;38340 -2;44923 -1;29821 -1;41006 -2;45344 -1;33382 -2;41195 -2;45136 -2;45436 -2;36167 -2;42136 -2;45628 -2;46228 -2;41915 -1;46366 -2;46448 -1;42224 -1;46454 -2;46571 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13607 B15744.0;26999 B15744.57;38340 B15744.58;38340 B15744.59;44923 B15744.60;29821 B15744.17;41006 B15744.18;41006 B15744.19;45344 B15744.20;33382 B15744.41;41195 B15744.42;45136 B15744.43;45436 B15744.44;36167 B15744.21;42136 B15744.22;45628 B15744.23;46228 B15744.24;33382 B15744.53;45136 B15744.64;41195 B15744.55;45436 B15744.65;36167 B15744.25;45628 B15744.26;42136 B15744.27;46228 B15744.28;41915 B15744.67;46366 B15744.66;46366 B15744.47;46448 B15744.48;42224 B15744.29;46454 B15744.30;46454 B15744.31;46571 B15744.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13611 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-148331) 67108864, degreeTerms% "13611 1;13617 -1;23006 -1;23981 -1;29187 -1;33971 -1;29393 -1;34095 -1;35940 -1;40084 -1;31457 -1;34100 -1;39024 -1;40091 -1;39500 -1;40651 -1;44389 -1;44633 -1;38342 -1;44924 -1;41014 -1;45345 -1;41189 -1;45434 -1;42139 -1;46231 -1;45148 -1;45451 -1;45657 -1;46249 -1;46366 -1;46449 -1;46457 -1;46572 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13617 B15744.0;23006 B15744.62;23981 B15744.63;29187 B15744.2;33971 B15744.4;29393 B15744.34;34095 B15744.36;35940 B15744.6;40084 B15744.8;31457 B15744.50;34100 B15744.52;39024 B15744.10;40091 B15744.12;39500 B15744.38;40651 B15744.40;44389 B15744.14;44633 B15744.16;38342 B15744.58;44924 B15744.60;41014 B15744.18;45345 B15744.20;41189 B15744.42;45434 B15744.44;42139 B15744.22;46231 B15744.24;45148 B15744.54;45451 B15744.65;45657 B15744.26;46249 B15744.28;46366 B15744.88;46449 B15744.48;46457 B15744.30;46572 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13611 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1211043) 67108864, degreeTerms% "13611 1;13616 -1;23008 -1;23981 -1;29192 -1;33971 -1;31446 -1;34095 -1;39020 -1;40084 -1;29402 -1;34100 -1;35950 -1;40091 -1;39502 -1;40651 -1;44393 -1;44633 -1;38349 -1;44924 -1;41033 -1;45345 -1;45131 -1;45434 -1;45630 -1;46231 -1;41225 -1;45451 -1;42181 -1;46249 -1;46381 -1;46449 -1;46485 -1;46572 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13616 B15744.0;23008 B15744.70;23981 B15744.63;29192 B15744.3;33971 B15744.4;31446 B15744.35;34095 B15744.36;39020 B15744.7;40084 B15744.8;29402 B15744.51;34100 B15744.52;35950 B15744.11;40091 B15744.12;39502 B15744.39;40651 B15744.40;44393 B15744.15;44633 B15744.16;38349 B15744.59;44924 B15744.60;41033 B15744.19;45345 B15744.20;45131 B15744.43;45434 B15744.44;45630 B15744.23;46231 B15744.24;41225 B15744.55;45451 B15744.65;42181 B15744.27;46249 B15744.28;46381 B15744.81;46449 B15744.48;46485 B15744.31;46572 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13611 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-30509) 8388608, degreeTerms% "13611 1;13615 -1;25712 -1;29187 -1;29192 -1;33971 -1;29760 -1;35940 -1;39020 -1;40084 -1;29787 -1;39024 -1;35950 -1;40091 -1;40916 -1;44389 -1;44393 -1;44633 -1;29828 -1;41014 -1;41033 -1;45345 -1;36169 -1;42139 -1;45630 -1;46231 -1;36184 -1;45657 -1;42181 -1;46249 -1;42231 -1;46457 -1;46485 -1;46572 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13615 B15744.0;25712 B15744.1;29187 B15744.2;29192 B15744.3;33971 B15744.4;29760 B15744.5;35940 B15744.6;39020 B15744.7;40084 B15744.8;29787 B15744.9;39024 B15744.10;35950 B15744.11;40091 B15744.12;40916 B15744.13;44389 B15744.14;44393 B15744.15;44633 B15744.16;29828 B15744.17;41014 B15744.18;41033 B15744.19;45345 B15744.20;36169 B15744.21;42139 B15744.22;45630 B15744.23;46231 B15744.24;36184 B15744.25;45657 B15744.26;42181 B15744.27;46249 B15744.28;42231 B15744.29;46457 B15744.30;46485 B15744.31;46572 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13611 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-492259) 33554432, degreeTerms% "13611 1;13614 -1;26163 -1;29393 -1;31446 -1;34095 -1;29760 -1;35940 -1;39020 -1;40084 -1;37057 -1;39500 -1;39502 -1;40651 -1;40916 -1;44389 -1;44393 -1;44633 -1;33375 -1;41189 -1;45131 -1;45434 -1;36169 -1;42139 -1;45630 -1;46231 -1;41915 -1;46366 -1;46381 -1;46449 -1;42231 -1;46457 -1;46485 -1;46572 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13614 B15744.0;26163 B15744.33;29393 B15744.34;31446 B15744.35;34095 B15744.36;29760 B15744.5;35940 B15744.6;39020 B15744.7;40084 B15744.8;37057 B15744.37;39500 B15744.38;39502 B15744.39;40651 B15744.40;40916 B15744.13;44389 B15744.14;44393 B15744.15;44633 B15744.16;33375 B15744.41;41189 B15744.42;45131 B15744.43;45434 B15744.44;36169 B15744.21;42139 B15744.22;45630 B15744.23;46231 B15744.24;41915 B15744.45;46366 B15744.88;46381 B15744.81;46449 B15744.48;42231 B15744.29;46457 B15744.30;46485 B15744.31;46572 B15744.32"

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

end EN.Certificate.ReplayDegreeRows.Rows15856
end
