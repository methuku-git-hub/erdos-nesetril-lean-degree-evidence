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
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskMoves.Rows15744
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011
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
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062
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
public import ENReplay.Keys.P074
public import ENReplay.Keys.P075

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows15872

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13611 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1330413) 67108864, degreeTerms% "13611 1;13613 -1;26186 -1;31457 -1;29402 -1;34100 -1;29787 -1;39024 -1;35950 -1;40091 -1;37057 -1;39500 -1;39502 -1;40651 -1;40916 -1;44389 -1;44393 -1;44633 -1;33392 -1;45148 -1;41225 -1;45451 -1;36184 -1;45657 -1;42181 -1;46249 -1;41915 -1;46366 -1;46381 -1;46449 -1;42231 -1;46457 -1;46485 -1;46572 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13613 B15744.0;26186 B15744.49;31457 B15744.50;29402 B15744.51;34100 B15744.52;29787 B15744.9;39024 B15744.10;35950 B15744.11;40091 B15744.12;37057 B15744.37;39500 B15744.38;39502 B15744.39;40651 B15744.40;40916 B15744.13;44389 B15744.14;44393 B15744.15;44633 B15744.16;33392 B15744.53;45148 B15744.54;41225 B15744.55;45451 B15744.65;36184 B15744.25;45657 B15744.26;42181 B15744.27;46249 B15744.28;41915 B15744.45;46366 B15744.88;46381 B15744.81;46449 B15744.48;42231 B15744.29;46457 B15744.30;46485 B15744.31;46572 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13611 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-229279) 16777216, degreeTerms% "13611 1;13612 -1;27002 -1;38342 -1;38349 -1;44924 -1;29828 -1;41014 -1;41033 -1;45345 -1;33375 -1;41189 -1;45131 -1;45434 -1;36169 -1;42139 -1;45630 -1;46231 -1;33392 -1;45148 -1;41225 -1;45451 -1;36184 -1;45657 -1;42181 -1;46249 -1;41915 -1;46366 -1;46381 -1;46449 -1;42231 -1;46457 -1;46485 -1;46572 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13612 B15744.0;27002 B15744.57;38342 B15744.58;38349 B15744.59;44924 B15744.60;29828 B15744.17;41014 B15744.18;41033 B15744.19;45345 B15744.20;33375 B15744.41;41189 B15744.42;45131 B15744.43;45434 B15744.44;36169 B15744.21;42139 B15744.22;45630 B15744.23;46231 B15744.24;33392 B15744.53;45148 B15744.54;41225 B15744.55;45451 B15744.65;36184 B15744.25;45657 B15744.26;42181 B15744.27;46249 B15744.28;41915 B15744.45;46366 B15744.88;46381 B15744.81;46449 B15744.48;42231 B15744.29;46457 B15744.30;46485 B15744.31;46572 B15744.32"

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
  DegreeReuse.fromVerified 4 ⟨6010, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13618 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1812191) 67108864, degreeTerms% "13618 1;13622 -1;23009 -1;23982 -1;29202 -1;33974 -1;29398 -1;34098 -2;35956 -1;40094 -2;31452 -1;39029 -1;39499 -1;40650 -1;44396 -1;44634 -1;38352 -1;44925 -1;41069 -1;45346 -1;41219 -1;45450 -2;42202 -1;46254 -2;45140 -1;45670 -1;46379 -1;46450 -1;46499 -1;46573 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13622 B15744.61;23009 B15744.62;23982 B15744.63;29202 B15744.2;33974 B15744.4;29398 B15744.34;34098 B15744.36;35956 B15744.6;40094 B15744.8;31452 B15744.50;34098 B15744.52;39029 B15744.10;40094 B15744.12;39499 B15744.38;40650 B15744.40;44396 B15744.14;44634 B15744.16;38352 B15744.58;44925 B15744.60;41069 B15744.18;45346 B15744.20;41219 B15744.42;45450 B15744.44;42202 B15744.22;46254 B15744.24;45140 B15744.54;45450 B15744.65;45670 B15744.26;46254 B15744.28;46379 B15744.88;46450 B15744.48;46499 B15744.30;46573 B15744.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13618 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1812191) 67108864, degreeTerms% "13618 1;13622 -1;23009 -1;23982 -1;29202 -1;33974 -1;31452 -1;34098 -2;39029 -1;40094 -2;29398 -1;35956 -1;39499 -1;40650 -1;44396 -1;44634 -1;38352 -1;44925 -1;41069 -1;45346 -1;45140 -1;45450 -2;45670 -1;46254 -2;41219 -1;42202 -1;46379 -1;46450 -1;46499 -1;46573 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13622 B15744.61;23009 B15744.62;23982 B15744.63;29202 B15744.2;33974 B15744.4;29398 B15744.34;34098 B15744.36;35956 B15744.6;40094 B15744.8;31452 B15744.50;34098 B15744.52;39029 B15744.10;40094 B15744.12;39499 B15744.38;40650 B15744.40;44396 B15744.14;44634 B15744.16;38352 B15744.58;44925 B15744.60;41069 B15744.18;45346 B15744.20;41219 B15744.42;45450 B15744.44;42202 B15744.22;46254 B15744.24;45140 B15744.54;45450 B15744.65;45670 B15744.26;46254 B15744.28;46379 B15744.88;46450 B15744.48;46499 B15744.30;46573 B15744.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13618 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1969871) 67108864, degreeTerms% "13618 1;13621 -1;25725 -1;29202 -2;33974 -1;29805 -2;35956 -2;39029 -2;40094 -2;40938 -1;44396 -2;44634 -1;29854 -1;41069 -2;45346 -1;36198 -2;42202 -2;45670 -2;46254 -2;42265 -1;46499 -2;46573 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13621 B15744.0;25725 B15744.1;29202 B15744.2;29202 B15744.3;33974 B15744.4;29805 B15744.5;35956 B15744.6;39029 B15744.7;40094 B15744.8;29805 B15744.9;39029 B15744.10;35956 B15744.11;40094 B15744.12;40938 B15744.13;44396 B15744.14;44396 B15744.15;44634 B15744.16;29854 B15744.17;41069 B15744.18;41069 B15744.19;45346 B15744.20;36198 B15744.21;42202 B15744.22;45670 B15744.23;46254 B15744.24;36198 B15744.25;45670 B15744.26;42202 B15744.27;46254 B15744.28;42265 B15744.29;46499 B15744.30;46499 B15744.31;46573 B15744.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13618 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-159023) 8388608, degreeTerms% "13618 1;13620 -1;26180 -1;29398 -1;31452 -1;34098 -1;29805 -1;35956 -1;39029 -1;40094 -1;37055 -1;39499 -2;40650 -1;40938 -1;44396 -2;44634 -1;33385 -1;41219 -1;45140 -1;45450 -1;36198 -1;42202 -1;45670 -1;46254 -1;41914 -1;46379 -2;46450 -1;42265 -1;46499 -2;46573 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13620 B15744.61;26180 B15744.33;29398 B15744.34;31452 B15744.35;34098 B15744.36;29805 B15744.5;35956 B15744.6;39029 B15744.7;40094 B15744.8;37055 B15744.37;39499 B15744.38;39499 B15744.39;40650 B15744.40;40938 B15744.13;44396 B15744.14;44396 B15744.15;44634 B15744.16;33385 B15744.41;41219 B15744.42;45140 B15744.71;45450 B15744.44;36198 B15744.21;42202 B15744.22;45670 B15744.23;46254 B15744.24;41914 B15744.86;46379 B15744.88;46379 B15744.81;46450 B15744.48;42265 B15744.29;46499 B15744.30;46499 B15744.31;46573 B15744.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13618 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-159023) 8388608, degreeTerms% "13618 1;13620 -1;26180 -1;31452 -1;29398 -1;34098 -1;29805 -1;39029 -1;35956 -1;40094 -1;37055 -1;39499 -2;40650 -1;40938 -1;44396 -2;44634 -1;33385 -1;45140 -1;41219 -1;45450 -1;36198 -1;45670 -1;42202 -1;46254 -1;41914 -1;46379 -2;46450 -1;42265 -1;46499 -2;46573 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13620 B15744.61;26180 B15744.33;29398 B15744.34;31452 B15744.35;34098 B15744.36;29805 B15744.5;35956 B15744.6;39029 B15744.7;40094 B15744.8;37055 B15744.37;39499 B15744.38;39499 B15744.39;40650 B15744.40;40938 B15744.13;44396 B15744.14;44396 B15744.15;44634 B15744.16;33385 B15744.41;41219 B15744.42;45140 B15744.71;45450 B15744.44;36198 B15744.21;42202 B15744.22;45670 B15744.23;46254 B15744.24;41914 B15744.86;46379 B15744.88;46379 B15744.81;46450 B15744.48;42265 B15744.29;46499 B15744.30;46499 B15744.31;46573 B15744.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13618 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1046705) 67108864, degreeTerms% "13618 1;13619 -1;27010 -1;38352 -2;44925 -1;29854 -1;41069 -2;45346 -1;33385 -2;41219 -2;45140 -2;45450 -2;36198 -2;42202 -2;45670 -2;46254 -2;41914 -1;46379 -2;46450 -1;42265 -1;46499 -2;46573 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13619 B15744.0;27010 B15744.57;38352 B15744.58;38352 B15744.59;44925 B15744.60;29854 B15744.17;41069 B15744.18;41069 B15744.19;45346 B15744.20;33385 B15744.41;41219 B15744.42;45140 B15744.71;45450 B15744.44;36198 B15744.21;42202 B15744.22;45670 B15744.23;46254 B15744.24;33385 B15744.53;45140 B15744.54;41219 B15744.55;45450 B15744.65;36198 B15744.25;45670 B15744.26;42202 B15744.27;46254 B15744.28;41914 B15744.86;46379 B15744.88;46379 B15744.81;46450 B15744.48;42265 B15744.29;46499 B15744.30;46499 B15744.31;46573 B15744.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06010.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13623 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1047935) 67108864, degreeTerms% "13623 1;13627 -1;23010 -1;23983 -1;29281 -1;33975 -1;29491 -1;34104 -2;36043 -1;40095 -2;31473 -1;39032 -1;39514 -1;40656 -1;44400 -1;44635 -1;38555 -1;44926 -1;41607 -1;45347 -1;41662 -1;45456 -2;42972 -1;46256 -2;45309 -1;46199 -1;46394 -1;46574 -1;46725 -1;46825 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13627 B15744.90;23010 B15744.91;23983 B15744.92;29281 B15744.93;33975 B15744.94;29491 B15744.95;34104 B15744.96;36043 B15744.97;40095 B15744.98;31473 B15744.99;34104 B15744.100;39032 B15744.101;40095 B15744.102;39514 B15744.103;40656 B15744.104;44400 B15744.105;44635 B15744.106;38555 B15744.107;44926 B15744.108;41607 B15744.109;45347 B15744.110;41662 B15744.111;45456 B15744.112;42972 B15744.113;46256 B15744.114;45309 B15744.115;45456 B15744.116;46199 B15744.117;46256 B15744.118;46394 B15744.119;46574 B15744.120;46725 B15744.121;46825 B15744.122"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13623 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1047935) 67108864, degreeTerms% "13623 1;13627 -1;23010 -1;23983 -1;29281 -1;33975 -1;31473 -1;34104 -2;39032 -1;40095 -2;29491 -1;36043 -1;39514 -1;40656 -1;44400 -1;44635 -1;38555 -1;44926 -1;41607 -1;45347 -1;45309 -1;45456 -2;46199 -1;46256 -2;41662 -1;42972 -1;46394 -1;46574 -1;46725 -1;46825 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13627 B15744.90;23010 B15744.91;23983 B15744.92;29281 B15744.93;33975 B15744.94;29491 B15744.95;34104 B15744.96;36043 B15744.97;40095 B15744.98;31473 B15744.99;34104 B15744.100;39032 B15744.101;40095 B15744.102;39514 B15744.103;40656 B15744.104;44400 B15744.105;44635 B15744.106;38555 B15744.107;44926 B15744.108;41607 B15744.109;45347 B15744.110;41662 B15744.111;45456 B15744.112;42972 B15744.113;46256 B15744.114;45309 B15744.115;45456 B15744.116;46199 B15744.117;46256 B15744.118;46394 B15744.119;46574 B15744.120;46725 B15744.121;46825 B15744.122"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13623 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-104125) 8388608, degreeTerms% "13623 1;13626 -1;25945 -1;29281 -2;33975 -1;33295 -2;36043 -2;39032 -2;40095 -2;44178 -1;44400 -2;44635 -1;37433 -1;41607 -2;45347 -1;42213 -2;42972 -2;46199 -2;46256 -2;46629 -1;46725 -2;46825 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13626 B15744.123;25945 B15744.124;29281 B15744.93;29281 B15744.125;33975 B15744.94;33295 B15744.126;36043 B15744.97;39032 B15744.127;40095 B15744.98;33295 B15744.128;39032 B15744.101;36043 B15744.129;40095 B15744.102;44178 B15744.130;44400 B15744.105;44400 B15744.131;44635 B15744.106;37433 B15744.132;41607 B15744.109;41607 B15744.133;45347 B15744.110;42213 B15744.134;42972 B15744.113;46199 B15744.135;46256 B15744.114;42213 B15744.136;46199 B15744.117;42972 B15744.137;46256 B15744.118;46629 B15744.138;46725 B15744.121;46725 B15744.139;46825 B15744.122"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13623 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-888479) 67108864, degreeTerms% "13623 1;13625 -1;26877 -1;29491 -1;31473 -1;34104 -1;33295 -1;36043 -1;39032 -1;40095 -1;38722 -1;39514 -2;40656 -1;44178 -1;44400 -2;44635 -1;39504 -1;41662 -1;45309 -1;45456 -1;42213 -1;42972 -1;46199 -1;46256 -1;46364 -1;46394 -2;46574 -1;46629 -1;46725 -2;46825 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13625 B15744.90;26877 B15744.140;29491 B15744.95;31473 B15744.141;34104 B15744.96;33295 B15744.126;36043 B15744.97;39032 B15744.127;40095 B15744.98;38722 B15744.142;39514 B15744.103;39514 B15744.143;40656 B15744.104;44178 B15744.130;44400 B15744.105;44400 B15744.131;44635 B15744.106;39504 B15744.144;41662 B15744.111;45309 B15744.145;45456 B15744.112;42213 B15744.134;42972 B15744.113;46199 B15744.135;46256 B15744.114;46364 B15744.146;46394 B15744.119;46394 B15744.147;46574 B15744.120;46629 B15744.138;46725 B15744.121;46725 B15744.139;46825 B15744.122"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13623 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-888479) 67108864, degreeTerms% "13623 1;13625 -1;26877 -1;31473 -1;29491 -1;34104 -1;33295 -1;39032 -1;36043 -1;40095 -1;38722 -1;39514 -2;40656 -1;44178 -1;44400 -2;44635 -1;39504 -1;45309 -1;41662 -1;45456 -1;42213 -1;46199 -1;42972 -1;46256 -1;46364 -1;46394 -2;46574 -1;46629 -1;46725 -2;46825 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13625 B15744.90;26877 B15744.140;29491 B15744.95;31473 B15744.141;34104 B15744.96;33295 B15744.126;36043 B15744.97;39032 B15744.127;40095 B15744.98;38722 B15744.142;39514 B15744.103;39514 B15744.143;40656 B15744.104;44178 B15744.130;44400 B15744.105;44400 B15744.131;44635 B15744.106;39504 B15744.144;41662 B15744.111;45309 B15744.145;45456 B15744.112;42213 B15744.134;42972 B15744.113;46199 B15744.135;46256 B15744.114;46364 B15744.146;46394 B15744.119;46394 B15744.147;46574 B15744.120;46629 B15744.138;46725 B15744.121;46725 B15744.139;46825 B15744.122"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13623 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1083713) 67108864, degreeTerms% "13623 1;13624 -1;36810 -1;38555 -2;44926 -1;37433 -1;41607 -2;45347 -1;39504 -2;41662 -2;45309 -2;45456 -2;42213 -2;42972 -2;46199 -2;46256 -2;46364 -1;46394 -2;46574 -1;46629 -1;46725 -2;46825 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13624 B15744.123;36810 B15744.148;38555 B15744.107;38555 B15744.149;44926 B15744.108;37433 B15744.132;41607 B15744.109;41607 B15744.133;45347 B15744.110;39504 B15744.144;41662 B15744.111;45309 B15744.145;45456 B15744.112;42213 B15744.134;42972 B15744.113;46199 B15744.135;46256 B15744.114;39504 B15744.150;45309 B15744.115;41662 B15744.151;45456 B15744.116;42213 B15744.136;46199 B15744.117;42972 B15744.137;46256 B15744.118;46364 B15744.146;46394 B15744.119;46394 B15744.147;46574 B15744.120;46629 B15744.138;46725 B15744.121;46725 B15744.139;46825 B15744.122"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13628 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1153009) 67108864, degreeTerms% "13628 1;13634 -1;23011 -1;23984 -1;29270 -1;33976 -1;29492 -1;34105 -1;36034 -1;40096 -1;31475 -1;34110 -1;39033 -1;40100 -1;39516 -1;40658 -1;44401 -1;44636 -1;38545 -1;44928 -1;41590 -1;45349 -1;41639 -1;45458 -1;42955 -1;46258 -1;45315 -1;45463 -1;46204 -1;46262 -1;46397 -1;46577 -1;46726 -1;46826 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13634 B15744.123;23011 B15744.91;23984 B15744.92;29270 B15744.93;33976 B15744.94;29492 B15744.95;34105 B15744.96;36034 B15744.97;40096 B15744.98;31475 B15744.99;34110 B15744.100;39033 B15744.101;40100 B15744.102;39516 B15744.103;40658 B15744.104;44401 B15744.105;44636 B15744.106;38545 B15744.107;44928 B15744.108;41590 B15744.109;45349 B15744.110;41639 B15744.111;45458 B15744.112;42955 B15744.113;46258 B15744.114;45315 B15744.115;45463 B15744.116;46204 B15744.117;46262 B15744.118;46397 B15744.119;46577 B15744.120;46726 B15744.121;46826 B15744.122"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13628 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-548227) 33554432, degreeTerms% "13628 1;13633 -1;23015 -1;23984 -1;29285 -1;33976 -1;31478 -1;34105 -1;39037 -1;40096 -1;29500 -1;34110 -1;36047 -1;40100 -1;39520 -1;40658 -1;44404 -1;44636 -1;38561 -1;44928 -1;41610 -1;45349 -1;45297 -1;45458 -1;46200 -1;46258 -1;41669 -1;45463 -1;42976 -1;46262 -1;46400 -1;46577 -1;46729 -1;46826 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13633 B15744.123;23015 B15744.152;23984 B15744.92;29285 B15744.125;33976 B15744.94;31478 B15744.141;34105 B15744.96;39037 B15744.127;40096 B15744.98;29500 B15744.153;34110 B15744.100;36047 B15744.129;40100 B15744.102;39520 B15744.143;40658 B15744.104;44404 B15744.131;44636 B15744.106;38561 B15744.149;44928 B15744.108;41610 B15744.133;45349 B15744.110;45297 B15744.145;45458 B15744.112;46200 B15744.135;46258 B15744.114;41669 B15744.151;45463 B15744.116;42976 B15744.137;46262 B15744.118;46400 B15744.147;46577 B15744.120;46729 B15744.139;46826 B15744.122"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15872
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15888

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13628 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-390233) 33554432, degreeTerms% "13628 1;13632 -1;25925 -1;29270 -1;29285 -1;33976 -1;33246 -1;36034 -1;39037 -1;40096 -1;33256 -1;39033 -1;36047 -1;40100 -1;44179 -1;44401 -1;44404 -1;44636 -1;37402 -1;41590 -1;41610 -1;45349 -1;42153 -1;42955 -1;46200 -1;46258 -1;42164 -1;46204 -1;42976 -1;46262 -1;46630 -1;46726 -1;46729 -1;46826 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13632 B15744.123;25925 B15744.124;29270 B15744.93;29285 B15744.125;33976 B15744.94;33246 B15744.126;36034 B15744.97;39037 B15744.127;40096 B15744.98;33256 B15744.128;39033 B15744.101;36047 B15744.129;40100 B15744.102;44179 B15744.130;44401 B15744.105;44404 B15744.131;44636 B15744.106;37402 B15744.132;41590 B15744.109;41610 B15744.133;45349 B15744.110;42153 B15744.134;42955 B15744.113;46200 B15744.135;46258 B15744.114;42164 B15744.136;46204 B15744.117;42976 B15744.137;46262 B15744.118;46630 B15744.138;46726 B15744.121;46729 B15744.139;46826 B15744.122"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13628 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-264845) 16777216, degreeTerms% "13628 1;13631 -1;26878 -1;29492 -1;31478 -1;34105 -1;33246 -1;36034 -1;39037 -1;40096 -1;38724 -1;39516 -1;39520 -1;40658 -1;44179 -1;44401 -1;44404 -1;44636 -1;39500 -1;41639 -1;45297 -1;45458 -1;42153 -1;42955 -1;46200 -1;46258 -1;46366 -1;46397 -1;46400 -1;46577 -1;46630 -1;46726 -1;46729 -1;46826 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13631 B15744.123;26878 B15744.140;29492 B15744.95;31478 B15744.141;34105 B15744.96;33246 B15744.126;36034 B15744.97;39037 B15744.127;40096 B15744.98;38724 B15744.142;39516 B15744.103;39520 B15744.143;40658 B15744.104;44179 B15744.130;44401 B15744.105;44404 B15744.131;44636 B15744.106;39500 B15744.144;41639 B15744.111;45297 B15744.145;45458 B15744.112;42153 B15744.134;42955 B15744.113;46200 B15744.135;46258 B15744.114;46366 B15744.146;46397 B15744.119;46400 B15744.147;46577 B15744.120;46630 B15744.138;46726 B15744.121;46729 B15744.139;46826 B15744.122"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13628 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-90891) 4194304, degreeTerms% "13628 1;13630 -1;26881 -1;31475 -1;29500 -1;34110 -1;33256 -1;39033 -1;36047 -1;40100 -1;38724 -1;39516 -1;39520 -1;40658 -1;44179 -1;44401 -1;44404 -1;44636 -1;39506 -1;45315 -1;41669 -1;45463 -1;42164 -1;46204 -1;42976 -1;46262 -1;46366 -1;46397 -1;46400 -1;46577 -1;46630 -1;46726 -1;46729 -1;46826 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13630 B15744.123;26881 B15744.154;31475 B15744.99;29500 B15744.153;34110 B15744.100;33256 B15744.128;39033 B15744.101;36047 B15744.129;40100 B15744.102;38724 B15744.142;39516 B15744.103;39520 B15744.143;40658 B15744.104;44179 B15744.130;44401 B15744.105;44404 B15744.131;44636 B15744.106;39506 B15744.150;45315 B15744.115;41669 B15744.151;45463 B15744.116;42164 B15744.136;46204 B15744.117;42976 B15744.137;46262 B15744.118;46366 B15744.146;46397 B15744.119;46400 B15744.147;46577 B15744.120;46630 B15744.138;46726 B15744.121;46729 B15744.139;46826 B15744.122"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13628 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-642109) 33554432, degreeTerms% "13628 1;13629 -1;36800 -1;38545 -1;38561 -1;44928 -1;37402 -1;41590 -1;41610 -1;45349 -1;39500 -1;41639 -1;45297 -1;45458 -1;42153 -1;42955 -1;46200 -1;46258 -1;39506 -1;45315 -1;41669 -1;45463 -1;42164 -1;46204 -1;42976 -1;46262 -1;46366 -1;46397 -1;46400 -1;46577 -1;46630 -1;46726 -1;46729 -1;46826 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13629 B15744.123;36800 B15744.148;38545 B15744.107;38561 B15744.149;44928 B15744.108;37402 B15744.132;41590 B15744.109;41610 B15744.133;45349 B15744.110;39500 B15744.144;41639 B15744.111;45297 B15744.145;45458 B15744.112;42153 B15744.134;42955 B15744.113;46200 B15744.135;46258 B15744.114;39506 B15744.150;45315 B15744.115;41669 B15744.151;45463 B15744.116;42164 B15744.136;46204 B15744.117;42976 B15744.137;46262 B15744.118;46366 B15744.146;46397 B15744.119;46400 B15744.147;46577 B15744.120;46630 B15744.138;46726 B15744.121;46729 B15744.139;46826 B15744.122"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13635 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1169671) 67108864, degreeTerms% "13635 1;13641 -1;23012 -1;23985 -1;29282 -1;33977 -1;29493 -1;34106 -1;36045 -1;40098 -1;31474 -1;34109 -1;39034 -1;40101 -1;39515 -1;40657 -1;44402 -1;44637 -1;38556 -1;44929 -1;41609 -1;45350 -1;41664 -1;45459 -1;42974 -1;46259 -1;45312 -1;45462 -1;46205 -1;46263 -1;46396 -1;46576 -1;46727 -1;46827 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13641 B15744.123;23012 B15744.91;23985 B15744.92;29282 B15744.93;33977 B15744.94;29493 B15744.95;34106 B15744.96;36045 B15744.97;40098 B15744.98;31474 B15744.99;34109 B15744.100;39034 B15744.101;40101 B15744.102;39515 B15744.103;40657 B15744.104;44402 B15744.105;44637 B15744.106;38556 B15744.107;44929 B15744.108;41609 B15744.109;45350 B15744.110;41664 B15744.111;45459 B15744.112;42974 B15744.113;46259 B15744.114;45312 B15744.115;45462 B15744.116;46205 B15744.117;46263 B15744.118;46396 B15744.119;46576 B15744.120;46727 B15744.121;46827 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13635 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1682495) 67108864, degreeTerms% "13635 1;13640 -1;23016 -1;23985 -1;29289 -1;33977 -1;31479 -1;34106 -1;39038 -1;40098 -1;29496 -1;34109 -1;36049 -1;40101 -1;39519 -1;40657 -1;44405 -1;44637 -1;38563 -1;44929 -1;41613 -1;45350 -1;45311 -1;45459 -1;46201 -1;46259 -1;41666 -1;45462 -1;42979 -1;46263 -1;46399 -1;46576 -1;46730 -1;46827 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13640 B15744.123;23016 B15744.152;23985 B15744.92;29289 B15744.125;33977 B15744.94;31479 B15744.141;34106 B15744.96;39038 B15744.127;40098 B15744.98;29496 B15744.153;34109 B15744.100;36049 B15744.129;40101 B15744.102;39519 B15744.143;40657 B15744.104;44405 B15744.131;44637 B15744.106;38563 B15744.149;44929 B15744.108;41613 B15744.133;45350 B15744.110;45311 B15744.145;45459 B15744.112;46201 B15744.135;46259 B15744.114;41666 B15744.151;45462 B15744.116;42979 B15744.137;46263 B15744.118;46399 B15744.147;46576 B15744.120;46730 B15744.139;46827 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13635 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1758011) 67108864, degreeTerms% "13635 1;13639 -1;25946 -1;29282 -1;29289 -1;33977 -1;33297 -1;36045 -1;39038 -1;40098 -1;33280 -1;39034 -1;36049 -1;40101 -1;44180 -1;44402 -1;44405 -1;44637 -1;37434 -1;41609 -1;41613 -1;45350 -1;42214 -1;42974 -1;46201 -1;46259 -1;42191 -1;46205 -1;42979 -1;46263 -1;46631 -1;46727 -1;46730 -1;46827 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13639 B15744.123;25946 B15744.124;29282 B15744.93;29289 B15744.125;33977 B15744.94;33297 B15744.126;36045 B15744.97;39038 B15744.127;40098 B15744.98;33280 B15744.128;39034 B15744.101;36049 B15744.129;40101 B15744.102;44180 B15744.130;44402 B15744.105;44405 B15744.131;44637 B15744.106;37434 B15744.132;41609 B15744.109;41613 B15744.133;45350 B15744.110;42214 B15744.134;42974 B15744.113;46201 B15744.135;46259 B15744.114;42191 B15744.136;46205 B15744.117;42979 B15744.137;46263 B15744.118;46631 B15744.138;46727 B15744.121;46730 B15744.139;46827 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13635 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-876637) 67108864, degreeTerms% "13635 1;13638 -1;26879 -1;29493 -1;31479 -1;34106 -1;33297 -1;36045 -1;39038 -1;40098 -1;38723 -1;39515 -1;39519 -1;40657 -1;44180 -1;44402 -1;44405 -1;44637 -1;39505 -1;41664 -1;45311 -1;45459 -1;42214 -1;42974 -1;46201 -1;46259 -1;46365 -1;46396 -1;46399 -1;46576 -1;46631 -1;46727 -1;46730 -1;46827 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13638 B15744.123;26879 B15744.140;29493 B15744.95;31479 B15744.141;34106 B15744.96;33297 B15744.126;36045 B15744.97;39038 B15744.127;40098 B15744.98;38723 B15744.142;39515 B15744.103;39519 B15744.143;40657 B15744.104;44180 B15744.130;44402 B15744.105;44405 B15744.131;44637 B15744.106;39505 B15744.144;41664 B15744.111;45311 B15744.145;45459 B15744.112;42214 B15744.134;42974 B15744.113;46201 B15744.135;46259 B15744.114;46365 B15744.146;46396 B15744.119;46399 B15744.147;46576 B15744.120;46631 B15744.138;46727 B15744.121;46730 B15744.139;46827 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13635 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-958933) 67108864, degreeTerms% "13635 1;13637 -1;26843 -1;31474 -1;29496 -1;34109 -1;33280 -1;39034 -1;36049 -1;40101 -1;38723 -1;39515 -1;39519 -1;40657 -1;44180 -1;44402 -1;44405 -1;44637 -1;39455 -1;45312 -1;41666 -1;45462 -1;42191 -1;46205 -1;42979 -1;46263 -1;46365 -1;46396 -1;46399 -1;46576 -1;46631 -1;46727 -1;46730 -1;46827 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13637 B15744.123;26843 B15744.154;31474 B15744.99;29496 B15744.153;34109 B15744.100;33280 B15744.128;39034 B15744.101;36049 B15744.129;40101 B15744.102;38723 B15744.142;39515 B15744.103;39519 B15744.143;40657 B15744.104;44180 B15744.130;44402 B15744.105;44405 B15744.131;44637 B15744.106;39455 B15744.150;45312 B15744.115;41666 B15744.151;45462 B15744.116;42191 B15744.136;46205 B15744.117;42979 B15744.137;46263 B15744.118;46365 B15744.146;46396 B15744.119;46399 B15744.147;46576 B15744.120;46631 B15744.138;46727 B15744.121;46730 B15744.139;46827 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13635 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-591557) 33554432, degreeTerms% "13635 1;13636 -1;36811 -1;38556 -1;38563 -1;44929 -1;37434 -1;41609 -1;41613 -1;45350 -1;39505 -1;41664 -1;45311 -1;45459 -1;42214 -1;42974 -1;46201 -1;46259 -1;39455 -1;45312 -1;41666 -1;45462 -1;42191 -1;46205 -1;42979 -1;46263 -1;46365 -1;46396 -1;46399 -1;46576 -1;46631 -1;46727 -1;46730 -1;46827 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13636 B15744.123;36811 B15744.148;38556 B15744.107;38563 B15744.149;44929 B15744.108;37434 B15744.132;41609 B15744.109;41613 B15744.133;45350 B15744.110;39505 B15744.144;41664 B15744.111;45311 B15744.145;45459 B15744.112;42214 B15744.134;42974 B15744.113;46201 B15744.135;46259 B15744.114;39455 B15744.150;45312 B15744.115;41666 B15744.151;45462 B15744.116;42191 B15744.136;46205 B15744.117;42979 B15744.137;46263 B15744.118;46365 B15744.146;46396 B15744.119;46399 B15744.147;46576 B15744.120;46631 B15744.138;46727 B15744.121;46730 B15744.139;46827 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13642 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-326031) 33554432, degreeTerms% "13642 1;13648 -1;23013 -1;23986 -1;29283 -1;33979 -1;29494 -1;34108 -1;36044 -1;40099 -1;31477 -1;34112 -1;39036 -1;40103 -1;39518 -1;40659 -1;44403 -1;44638 -1;38534 -1;44927 -1;41596 -1;45351 -1;41651 -1;45460 -1;42964 -1;46260 -1;45318 -1;45464 -1;46206 -1;46264 -1;46398 -1;46578 -1;46728 -1;46828 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13648 B15744.123;23013 B15744.91;23986 B15744.92;29283 B15744.93;33979 B15744.94;29494 B15744.95;34108 B15744.96;36044 B15744.97;40099 B15744.98;31477 B15744.99;34112 B15744.100;39036 B15744.101;40103 B15744.102;39518 B15744.103;40659 B15744.104;44403 B15744.105;44638 B15744.106;38534 B15744.107;44927 B15744.108;41596 B15744.109;45351 B15744.110;41651 B15744.111;45460 B15744.112;42964 B15744.113;46260 B15744.114;45318 B15744.115;45464 B15744.116;46206 B15744.117;46264 B15744.118;46398 B15744.119;46578 B15744.120;46728 B15744.121;46828 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13642 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-194267) 33554432, degreeTerms% "13642 1;13647 -1;23017 -1;23986 -1;29290 -1;33979 -1;31480 -1;34108 -1;39039 -1;40099 -1;29501 -1;34112 -1;36051 -1;40103 -1;39521 -1;40659 -1;44406 -1;44638 -1;38558 -1;44927 -1;41615 -1;45351 -1;45310 -1;45460 -1;46202 -1;46260 -1;41671 -1;45464 -1;42982 -1;46264 -1;46401 -1;46578 -1;46731 -1;46828 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13647 B15744.123;23017 B15744.152;23986 B15744.92;29290 B15744.125;33979 B15744.94;31480 B15744.141;34108 B15744.96;39039 B15744.127;40099 B15744.98;29501 B15744.153;34112 B15744.100;36051 B15744.129;40103 B15744.102;39521 B15744.143;40659 B15744.104;44406 B15744.131;44638 B15744.106;38558 B15744.149;44927 B15744.108;41615 B15744.133;45351 B15744.110;45310 B15744.145;45460 B15744.112;46202 B15744.135;46260 B15744.114;41671 B15744.151;45464 B15744.116;42982 B15744.137;46264 B15744.118;46401 B15744.147;46578 B15744.120;46731 B15744.139;46828 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13642 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1268659) 67108864, degreeTerms% "13642 1;13646 -1;25947 -1;29283 -1;29290 -1;33979 -1;33296 -1;36044 -1;39039 -1;40099 -1;33298 -1;39036 -1;36051 -1;40103 -1;44181 -1;44403 -1;44406 -1;44638 -1;37425 -1;41596 -1;41615 -1;45351 -1;42209 -1;42964 -1;46202 -1;46260 -1;42215 -1;46206 -1;42982 -1;46264 -1;46632 -1;46728 -1;46731 -1;46828 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13646 B15744.123;25947 B15744.124;29283 B15744.93;29290 B15744.125;33979 B15744.94;33296 B15744.126;36044 B15744.97;39039 B15744.127;40099 B15744.98;33298 B15744.128;39036 B15744.101;36051 B15744.129;40103 B15744.102;44181 B15744.130;44403 B15744.105;44406 B15744.131;44638 B15744.106;37425 B15744.132;41596 B15744.109;41615 B15744.133;45351 B15744.110;42209 B15744.134;42964 B15744.113;46202 B15744.135;46260 B15744.114;42215 B15744.136;46206 B15744.117;42982 B15744.137;46264 B15744.118;46632 B15744.138;46728 B15744.121;46731 B15744.139;46828 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13642 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-210041) 33554432, degreeTerms% "13642 1;13645 -1;26880 -1;29494 -1;31480 -1;34108 -1;33296 -1;36044 -1;39039 -1;40099 -1;38725 -1;39518 -1;39521 -1;40659 -1;44181 -1;44403 -1;44406 -1;44638 -1;39482 -1;41651 -1;45310 -1;45460 -1;42209 -1;42964 -1;46202 -1;46260 -1;46367 -1;46398 -1;46401 -1;46578 -1;46632 -1;46728 -1;46731 -1;46828 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13645 B15744.123;26880 B15744.140;29494 B15744.95;31480 B15744.141;34108 B15744.96;33296 B15744.126;36044 B15744.97;39039 B15744.127;40099 B15744.98;38725 B15744.142;39518 B15744.103;39521 B15744.143;40659 B15744.104;44181 B15744.130;44403 B15744.105;44406 B15744.131;44638 B15744.106;39482 B15744.144;41651 B15744.111;45310 B15744.145;45460 B15744.112;42209 B15744.134;42964 B15744.113;46202 B15744.135;46260 B15744.114;46367 B15744.146;46398 B15744.119;46401 B15744.147;46578 B15744.120;46632 B15744.138;46728 B15744.121;46731 B15744.139;46828 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13642 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1041713) 67108864, degreeTerms% "13642 1;13644 -1;26882 -1;31477 -1;29501 -1;34112 -1;33298 -1;39036 -1;36051 -1;40103 -1;38725 -1;39518 -1;39521 -1;40659 -1;44181 -1;44403 -1;44406 -1;44638 -1;39489 -1;45318 -1;41671 -1;45464 -1;42215 -1;46206 -1;42982 -1;46264 -1;46367 -1;46398 -1;46401 -1;46578 -1;46632 -1;46728 -1;46731 -1;46828 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13644 B15744.123;26882 B15744.154;31477 B15744.99;29501 B15744.153;34112 B15744.100;33298 B15744.128;39036 B15744.101;36051 B15744.129;40103 B15744.102;38725 B15744.142;39518 B15744.103;39521 B15744.143;40659 B15744.104;44181 B15744.130;44403 B15744.105;44406 B15744.131;44638 B15744.106;39489 B15744.150;45318 B15744.115;41671 B15744.151;45464 B15744.116;42215 B15744.136;46206 B15744.117;42982 B15744.137;46264 B15744.118;46367 B15744.146;46398 B15744.119;46401 B15744.147;46578 B15744.120;46632 B15744.138;46728 B15744.121;46731 B15744.139;46828 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13642 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-164201) 16777216, degreeTerms% "13642 1;13643 -1;36786 -1;38534 -1;38558 -1;44927 -1;37425 -1;41596 -1;41615 -1;45351 -1;39482 -1;41651 -1;45310 -1;45460 -1;42209 -1;42964 -1;46202 -1;46260 -1;39489 -1;45318 -1;41671 -1;45464 -1;42215 -1;46206 -1;42982 -1;46264 -1;46367 -1;46398 -1;46401 -1;46578 -1;46632 -1;46728 -1;46731 -1;46828 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13643 B15744.123;36786 B15744.148;38534 B15744.107;38558 B15744.149;44927 B15744.108;37425 B15744.132;41596 B15744.109;41615 B15744.133;45351 B15744.110;39482 B15744.144;41651 B15744.111;45310 B15744.145;45460 B15744.112;42209 B15744.134;42964 B15744.113;46202 B15744.135;46260 B15744.114;39489 B15744.150;45318 B15744.115;41671 B15744.151;45464 B15744.116;42215 B15744.136;46206 B15744.117;42982 B15744.137;46264 B15744.118;46367 B15744.146;46398 B15744.119;46401 B15744.147;46578 B15744.120;46632 B15744.138;46728 B15744.121;46731 B15744.139;46828 B15744.122"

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

end EN.Certificate.ReplayDegreeRows.Rows15888
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15904

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13649 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-796765) 67108864, degreeTerms% "13649 1;13655 -1;23018 -1;23987 -1;29286 -1;33980 -1;29497 -1;34113 -1;36046 -1;40104 -1;31484 -1;34116 -1;39041 -1;40106 -1;39523 -1;40661 -1;44407 -1;44640 -1;38560 -1;44931 -1;41600 -1;45354 -1;41665 -1;45467 -1;42975 -1;46268 -1;45316 -1;45469 -1;46211 -1;46269 -1;46406 -1;46582 -1;46732 -1;46829 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13655 B15744.123;23018 B15744.91;23987 B15744.92;29286 B15744.93;33980 B15744.94;29497 B15744.95;34113 B15744.96;36046 B15744.97;40104 B15744.98;31484 B15744.99;34116 B15744.100;39041 B15744.101;40106 B15744.102;39523 B15744.103;40661 B15744.104;44407 B15744.105;44640 B15744.106;38560 B15744.107;44931 B15744.108;41600 B15744.155;45354 B15744.110;41665 B15744.111;45467 B15744.112;42975 B15744.113;46268 B15744.114;45316 B15744.115;45469 B15744.116;46211 B15744.117;46269 B15744.118;46406 B15744.119;46582 B15744.120;46732 B15744.121;46829 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13649 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-342493) 33554432, degreeTerms% "13649 1;13654 -1;23019 -1;23987 -1;29287 -1;33980 -1;31481 -1;34113 -1;39040 -1;40104 -1;29502 -1;34116 -1;36048 -1;40106 -1;39525 -1;40661 -1;44408 -1;44640 -1;38562 -1;44931 -1;41612 -1;45354 -1;45301 -1;45467 -1;46210 -1;46268 -1;41670 -1;45469 -1;42978 -1;46269 -1;46407 -1;46582 -1;46733 -1;46829 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13654 B15744.123;23019 B15744.152;23987 B15744.92;29287 B15744.125;33980 B15744.94;31481 B15744.141;34113 B15744.96;39040 B15744.127;40104 B15744.98;29502 B15744.153;34116 B15744.100;36048 B15744.129;40106 B15744.102;39525 B15744.143;40661 B15744.104;44408 B15744.131;44640 B15744.106;38562 B15744.149;44931 B15744.108;41612 B15744.133;45354 B15744.110;45301 B15744.156;45467 B15744.112;46210 B15744.135;46268 B15744.114;41670 B15744.151;45469 B15744.116;42978 B15744.137;46269 B15744.118;46407 B15744.147;46582 B15744.120;46733 B15744.139;46829 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13649 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1133535) 67108864, degreeTerms% "13649 1;13653 -1;25934 -1;29286 -1;29287 -1;33980 -1;33235 -1;36046 -1;39040 -1;40104 -1;33265 -1;39041 -1;36048 -1;40106 -1;44182 -1;44407 -1;44408 -1;44640 -1;37412 -1;41600 -1;41612 -1;45354 -1;42141 -1;42975 -1;46210 -1;46268 -1;42183 -1;46211 -1;42978 -1;46269 -1;46633 -1;46732 -1;46733 -1;46829 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13653 B15744.123;25934 B15744.124;29286 B15744.93;29287 B15744.125;33980 B15744.94;33235 B15744.126;36046 B15744.97;39040 B15744.127;40104 B15744.98;33265 B15744.128;39041 B15744.101;36048 B15744.129;40106 B15744.102;44182 B15744.130;44407 B15744.105;44408 B15744.131;44640 B15744.106;37412 B15744.132;41600 B15744.155;41612 B15744.133;45354 B15744.110;42141 B15744.134;42975 B15744.113;46210 B15744.135;46268 B15744.114;42183 B15744.136;46211 B15744.117;42978 B15744.137;46269 B15744.118;46633 B15744.138;46732 B15744.121;46733 B15744.139;46829 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13649 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-888257) 67108864, degreeTerms% "13649 1;13652 -1;26853 -1;29497 -1;31481 -1;34113 -1;33235 -1;36046 -1;39040 -1;40104 -1;38727 -1;39523 -1;39525 -1;40661 -1;44182 -1;44407 -1;44408 -1;44640 -1;39444 -1;41665 -1;45301 -1;45467 -1;42141 -1;42975 -1;46210 -1;46268 -1;46371 -1;46406 -1;46407 -1;46582 -1;46633 -1;46732 -1;46733 -1;46829 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13652 B15744.123;26853 B15744.140;29497 B15744.95;31481 B15744.141;34113 B15744.96;33235 B15744.126;36046 B15744.97;39040 B15744.127;40104 B15744.98;38727 B15744.142;39523 B15744.103;39525 B15744.143;40661 B15744.104;44182 B15744.130;44407 B15744.105;44408 B15744.131;44640 B15744.106;39444 B15744.144;41665 B15744.111;45301 B15744.156;45467 B15744.112;42141 B15744.134;42975 B15744.113;46210 B15744.135;46268 B15744.114;46371 B15744.146;46406 B15744.119;46407 B15744.147;46582 B15744.120;46633 B15744.138;46732 B15744.121;46733 B15744.139;46829 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13649 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1197515) 67108864, degreeTerms% "13649 1;13651 -1;26883 -1;31484 -1;29502 -1;34116 -1;33265 -1;39041 -1;36048 -1;40106 -1;38727 -1;39523 -1;39525 -1;40661 -1;44182 -1;44407 -1;44408 -1;44640 -1;39507 -1;45316 -1;41670 -1;45469 -1;42183 -1;46211 -1;42978 -1;46269 -1;46371 -1;46406 -1;46407 -1;46582 -1;46633 -1;46732 -1;46733 -1;46829 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13651 B15744.123;26883 B15744.154;31484 B15744.99;29502 B15744.153;34116 B15744.100;33265 B15744.128;39041 B15744.101;36048 B15744.129;40106 B15744.102;38727 B15744.142;39523 B15744.103;39525 B15744.143;40661 B15744.104;44182 B15744.130;44407 B15744.105;44408 B15744.131;44640 B15744.106;39507 B15744.150;45316 B15744.115;41670 B15744.151;45469 B15744.116;42183 B15744.136;46211 B15744.117;42978 B15744.137;46269 B15744.118;46371 B15744.146;46406 B15744.119;46407 B15744.147;46582 B15744.120;46633 B15744.138;46732 B15744.121;46733 B15744.139;46829 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13649 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-785089) 33554432, degreeTerms% "13649 1;13650 -1;36806 -1;38560 -1;38562 -1;44931 -1;37412 -1;41600 -1;41612 -1;45354 -1;39444 -1;41665 -1;45301 -1;45467 -1;42141 -1;42975 -1;46210 -1;46268 -1;39507 -1;45316 -1;41670 -1;45469 -1;42183 -1;46211 -1;42978 -1;46269 -1;46371 -1;46406 -1;46407 -1;46582 -1;46633 -1;46732 -1;46733 -1;46829 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13650 B15744.123;36806 B15744.148;38560 B15744.107;38562 B15744.149;44931 B15744.108;37412 B15744.132;41600 B15744.155;41612 B15744.133;45354 B15744.110;39444 B15744.144;41665 B15744.111;45301 B15744.156;45467 B15744.112;42141 B15744.134;42975 B15744.113;46210 B15744.135;46268 B15744.114;39507 B15744.150;45316 B15744.115;41670 B15744.151;45469 B15744.116;42183 B15744.136;46211 B15744.117;42978 B15744.137;46269 B15744.118;46371 B15744.146;46406 B15744.119;46407 B15744.147;46582 B15744.120;46633 B15744.138;46732 B15744.121;46733 B15744.139;46829 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13656 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-809543) 67108864, degreeTerms% "13656 1;13660 -1;23020 -1;23988 -1;29291 -1;33982 -1;29498 -1;34114 -2;36050 -1;40108 -2;31482 -1;39043 -1;39522 -1;40660 -1;44409 -1;44641 -1;38564 -1;44932 -1;41614 -1;45355 -1;41668 -1;45468 -2;42981 -1;46270 -2;45314 -1;46212 -1;46405 -1;46581 -1;46734 -1;46830 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13660 B15744.90;23020 B15744.91;23988 B15744.92;29291 B15744.93;33982 B15744.94;29498 B15744.95;34114 B15744.96;36050 B15744.97;40108 B15744.98;31482 B15744.99;34114 B15744.100;39043 B15744.101;40108 B15744.102;39522 B15744.103;40660 B15744.104;44409 B15744.105;44641 B15744.106;38564 B15744.107;44932 B15744.108;41614 B15744.109;45355 B15744.110;41668 B15744.111;45468 B15744.112;42981 B15744.113;46270 B15744.114;45314 B15744.115;45468 B15744.116;46212 B15744.117;46270 B15744.118;46405 B15744.119;46581 B15744.120;46734 B15744.121;46830 B15744.122"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13656 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-809543) 67108864, degreeTerms% "13656 1;13660 -1;23020 -1;23988 -1;29291 -1;33982 -1;31482 -1;34114 -2;39043 -1;40108 -2;29498 -1;36050 -1;39522 -1;40660 -1;44409 -1;44641 -1;38564 -1;44932 -1;41614 -1;45355 -1;45314 -1;45468 -2;46212 -1;46270 -2;41668 -1;42981 -1;46405 -1;46581 -1;46734 -1;46830 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13660 B15744.90;23020 B15744.91;23988 B15744.92;29291 B15744.93;33982 B15744.94;29498 B15744.95;34114 B15744.96;36050 B15744.97;40108 B15744.98;31482 B15744.99;34114 B15744.100;39043 B15744.101;40108 B15744.102;39522 B15744.103;40660 B15744.104;44409 B15744.105;44641 B15744.106;38564 B15744.107;44932 B15744.108;41614 B15744.109;45355 B15744.110;41668 B15744.111;45468 B15744.112;42981 B15744.113;46270 B15744.114;45314 B15744.115;45468 B15744.116;46212 B15744.117;46270 B15744.118;46405 B15744.119;46581 B15744.120;46734 B15744.121;46830 B15744.122"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13656 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1567167) 67108864, degreeTerms% "13656 1;13659 -1;25948 -1;29291 -2;33982 -1;33286 -2;36050 -2;39043 -2;40108 -2;44184 -1;44409 -2;44641 -1;37435 -1;41614 -2;45355 -1;42204 -2;42981 -2;46212 -2;46270 -2;46634 -1;46734 -2;46830 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13659 B15744.123;25948 B15744.124;29291 B15744.93;29291 B15744.125;33982 B15744.94;33286 B15744.126;36050 B15744.97;39043 B15744.127;40108 B15744.98;33286 B15744.128;39043 B15744.101;36050 B15744.129;40108 B15744.102;44184 B15744.130;44409 B15744.105;44409 B15744.131;44641 B15744.106;37435 B15744.132;41614 B15744.109;41614 B15744.133;45355 B15744.110;42204 B15744.134;42981 B15744.113;46212 B15744.135;46270 B15744.114;42204 B15744.136;46212 B15744.117;42981 B15744.137;46270 B15744.118;46634 B15744.138;46734 B15744.121;46734 B15744.139;46830 B15744.122"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13656 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-198133) 16777216, degreeTerms% "13656 1;13658 -1;26862 -1;29498 -1;31482 -1;34114 -1;33286 -1;36050 -1;39043 -1;40108 -1;38726 -1;39522 -2;40660 -1;44184 -1;44409 -2;44641 -1;39465 -1;41668 -1;45314 -1;45468 -1;42204 -1;42981 -1;46212 -1;46270 -1;46370 -1;46405 -2;46581 -1;46634 -1;46734 -2;46830 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13658 B15744.90;26862 B15744.140;29498 B15744.95;31482 B15744.141;34114 B15744.96;33286 B15744.126;36050 B15744.97;39043 B15744.127;40108 B15744.98;38726 B15744.142;39522 B15744.103;39522 B15744.143;40660 B15744.104;44184 B15744.130;44409 B15744.105;44409 B15744.131;44641 B15744.106;39465 B15744.144;41668 B15744.111;45314 B15744.145;45468 B15744.112;42204 B15744.134;42981 B15744.113;46212 B15744.135;46270 B15744.114;46370 B15744.146;46405 B15744.119;46405 B15744.147;46581 B15744.120;46634 B15744.138;46734 B15744.121;46734 B15744.139;46830 B15744.122"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13656 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-198133) 16777216, degreeTerms% "13656 1;13658 -1;26862 -1;31482 -1;29498 -1;34114 -1;33286 -1;39043 -1;36050 -1;40108 -1;38726 -1;39522 -2;40660 -1;44184 -1;44409 -2;44641 -1;39465 -1;45314 -1;41668 -1;45468 -1;42204 -1;46212 -1;42981 -1;46270 -1;46370 -1;46405 -2;46581 -1;46634 -1;46734 -2;46830 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13658 B15744.90;26862 B15744.140;29498 B15744.95;31482 B15744.141;34114 B15744.96;33286 B15744.126;36050 B15744.97;39043 B15744.127;40108 B15744.98;38726 B15744.142;39522 B15744.103;39522 B15744.143;40660 B15744.104;44184 B15744.130;44409 B15744.105;44409 B15744.131;44641 B15744.106;39465 B15744.144;41668 B15744.111;45314 B15744.145;45468 B15744.112;42204 B15744.134;42981 B15744.113;46212 B15744.135;46270 B15744.114;46370 B15744.146;46405 B15744.119;46405 B15744.147;46581 B15744.120;46634 B15744.138;46734 B15744.121;46734 B15744.139;46830 B15744.122"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13656 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (56359) 67108864, degreeTerms% "13656 1;13657 -1;36812 -1;38564 -2;44932 -1;37435 -1;41614 -2;45355 -1;39465 -2;41668 -2;45314 -2;45468 -2;42204 -2;42981 -2;46212 -2;46270 -2;46370 -1;46405 -2;46581 -1;46634 -1;46734 -2;46830 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13657 B15744.123;36812 B15744.148;38564 B15744.107;38564 B15744.149;44932 B15744.108;37435 B15744.132;41614 B15744.109;41614 B15744.133;45355 B15744.110;39465 B15744.144;41668 B15744.111;45314 B15744.145;45468 B15744.112;42204 B15744.134;42981 B15744.113;46212 B15744.135;46270 B15744.114;39465 B15744.150;45314 B15744.115;41668 B15744.151;45468 B15744.116;42204 B15744.136;46212 B15744.117;42981 B15744.137;46270 B15744.118;46370 B15744.146;46405 B15744.119;46405 B15744.147;46581 B15744.120;46634 B15744.138;46734 B15744.121;46734 B15744.139;46830 B15744.122"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06011.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13661 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-244823) 16777216, degreeTerms% "13661 1;13667 -1;23021 -1;23989 -1;29269 -1;33983 -1;29503 -1;34117 -1;36033 -1;40109 -1;31485 -1;34167 -1;39045 -1;40155 -1;39539 -1;40671 -1;44411 -1;44642 -1;38544 -1;44945 -1;41588 -1;45369 -1;41637 -1;45483 -1;42953 -1;46271 -1;45336 -1;45533 -1;46235 -1;46305 -1;46408 -1;46583 -1;46735 -1;46831 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13667 B15744.123;23021 B15744.91;23989 B15744.92;29269 B15744.93;33983 B15744.94;29503 B15744.95;34117 B15744.96;36033 B15744.97;40109 B15744.98;31485 B15744.99;34167 B15744.100;39045 B15744.101;40155 B15744.102;39539 B15744.103;40671 B15744.104;44411 B15744.105;44642 B15744.106;38544 B15744.107;44945 B15744.108;41588 B15744.109;45369 B15744.110;41637 B15744.111;45483 B15744.112;42953 B15744.113;46271 B15744.114;45336 B15744.115;45533 B15744.116;46235 B15744.117;46305 B15744.118;46408 B15744.157;46583 B15744.158;46735 B15744.121;46831 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13661 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-137649) 8388608, degreeTerms% "13661 1;13666 -1;23055 -1;23989 -1;29319 -1;33983 -1;31500 -1;34117 -1;39087 -1;40109 -1;29563 -1;34167 -1;36076 -1;40155 -1;39577 -1;40671 -1;44441 -1;44642 -1;38600 -1;44945 -1;41607 -1;45369 -1;45296 -1;45483 -1;46199 -1;46271 -1;41718 -1;45533 -1;42997 -1;46305 -1;46435 -1;46583 -1;46759 -1;46831 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13666 B15744.123;23055 B15744.152;23989 B15744.92;29319 B15744.125;33983 B15744.94;31500 B15744.141;34117 B15744.96;39087 B15744.127;40109 B15744.98;29563 B15744.153;34167 B15744.100;36076 B15744.129;40155 B15744.102;39577 B15744.143;40671 B15744.104;44441 B15744.131;44642 B15744.106;38600 B15744.149;44945 B15744.108;41607 B15744.159;45369 B15744.110;45296 B15744.145;45483 B15744.112;46199 B15744.160;46271 B15744.114;41718 B15744.151;45533 B15744.116;42997 B15744.137;46305 B15744.118;46435 B15744.147;46583 B15744.158;46759 B15744.139;46831 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13661 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-283147) 33554432, degreeTerms% "13661 1;13665 -1;25920 -1;29269 -1;29319 -1;33983 -1;33239 -1;36033 -1;39087 -1;40109 -1;33250 -1;39045 -1;36076 -1;40155 -1;44186 -1;44411 -1;44441 -1;44642 -1;37394 -1;41588 -1;41607 -1;45369 -1;42145 -1;42953 -1;46199 -1;46271 -1;42157 -1;46235 -1;42997 -1;46305 -1;46635 -1;46735 -1;46759 -1;46831 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13665 B15744.123;25920 B15744.124;29269 B15744.93;29319 B15744.125;33983 B15744.94;33239 B15744.126;36033 B15744.97;39087 B15744.127;40109 B15744.98;33250 B15744.128;39045 B15744.101;36076 B15744.129;40155 B15744.102;44186 B15744.130;44411 B15744.105;44441 B15744.131;44642 B15744.106;37394 B15744.132;41588 B15744.109;41607 B15744.159;45369 B15744.110;42145 B15744.134;42953 B15744.113;46199 B15744.160;46271 B15744.114;42157 B15744.136;46235 B15744.117;42997 B15744.137;46305 B15744.118;46635 B15744.138;46735 B15744.121;46759 B15744.139;46831 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13661 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-531187) 67108864, degreeTerms% "13661 1;13664 -1;26884 -1;29503 -1;31500 -1;34117 -1;33239 -1;36033 -1;39087 -1;40109 -1;38735 -1;39539 -1;39577 -1;40671 -1;44186 -1;44411 -1;44441 -1;44642 -1;39499 -1;41637 -1;45296 -1;45483 -1;42145 -1;42953 -1;46199 -1;46271 -1;46379 -1;46408 -1;46435 -1;46583 -1;46635 -1;46735 -1;46759 -1;46831 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13664 B15744.123;26884 B15744.140;29503 B15744.95;31500 B15744.141;34117 B15744.96;33239 B15744.126;36033 B15744.97;39087 B15744.127;40109 B15744.98;38735 B15744.142;39539 B15744.103;39577 B15744.143;40671 B15744.104;44186 B15744.130;44411 B15744.105;44441 B15744.131;44642 B15744.106;39499 B15744.144;41637 B15744.111;45296 B15744.145;45483 B15744.112;42145 B15744.134;42953 B15744.113;46199 B15744.160;46271 B15744.114;46379 B15744.146;46408 B15744.157;46435 B15744.147;46583 B15744.158;46635 B15744.138;46735 B15744.121;46759 B15744.139;46831 B15744.122"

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

end EN.Certificate.ReplayDegreeRows.Rows15904
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15920

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13661 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-649851) 67108864, degreeTerms% "13661 1;13663 -1;26899 -1;31485 -1;29563 -1;34167 -1;33250 -1;39045 -1;36076 -1;40155 -1;38735 -1;39539 -1;39577 -1;40671 -1;44186 -1;44411 -1;44441 -1;44642 -1;39511 -1;45336 -1;41718 -1;45533 -1;42157 -1;46235 -1;42997 -1;46305 -1;46379 -1;46408 -1;46435 -1;46583 -1;46635 -1;46735 -1;46759 -1;46831 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13663 B15744.123;26899 B15744.154;31485 B15744.99;29563 B15744.153;34167 B15744.100;33250 B15744.128;39045 B15744.101;36076 B15744.129;40155 B15744.102;38735 B15744.142;39539 B15744.103;39577 B15744.143;40671 B15744.104;44186 B15744.130;44411 B15744.105;44441 B15744.131;44642 B15744.106;39511 B15744.150;45336 B15744.115;41718 B15744.151;45533 B15744.116;42157 B15744.136;46235 B15744.117;42997 B15744.137;46305 B15744.118;46379 B15744.146;46408 B15744.157;46435 B15744.147;46583 B15744.158;46635 B15744.138;46735 B15744.121;46759 B15744.139;46831 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13661 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-81587) 8388608, degreeTerms% "13661 1;13662 -1;36796 -1;38544 -1;38600 -1;44945 -1;37394 -1;41588 -1;41607 -1;45369 -1;39499 -1;41637 -1;45296 -1;45483 -1;42145 -1;42953 -1;46199 -1;46271 -1;39511 -1;45336 -1;41718 -1;45533 -1;42157 -1;46235 -1;42997 -1;46305 -1;46379 -1;46408 -1;46435 -1;46583 -1;46635 -1;46735 -1;46759 -1;46831 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13662 B15744.123;36796 B15744.148;38544 B15744.107;38600 B15744.149;44945 B15744.108;37394 B15744.132;41588 B15744.109;41607 B15744.159;45369 B15744.110;39499 B15744.144;41637 B15744.111;45296 B15744.145;45483 B15744.112;42145 B15744.134;42953 B15744.113;46199 B15744.160;46271 B15744.114;39511 B15744.150;45336 B15744.115;41718 B15744.151;45533 B15744.116;42157 B15744.136;46235 B15744.117;42997 B15744.137;46305 B15744.118;46379 B15744.146;46408 B15744.157;46435 B15744.147;46583 B15744.158;46635 B15744.138;46735 B15744.121;46759 B15744.139;46831 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13668 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-659101) 16777216, degreeTerms% "13668 1;13674 -1;23022 -1;23990 -1;29271 -1;33984 -1;29504 -1;34118 -1;36036 -1;40111 -1;31475 -1;34160 -1;39046 -1;40156 -1;39528 -1;40663 -1;44412 -1;44644 -1;38546 -1;44946 -1;41592 -1;45370 -1;41641 -1;45484 -1;42956 -1;46272 -1;45315 -1;45526 -1;46236 -1;46306 -1;46409 -1;46584 -1;46736 -1;46832 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13674 B15744.123;23022 B15744.91;23990 B15744.92;29271 B15744.93;33984 B15744.94;29504 B15744.95;34118 B15744.96;36036 B15744.97;40111 B15744.98;31475 B15744.161;34160 B15744.100;39046 B15744.101;40156 B15744.102;39528 B15744.103;40663 B15744.104;44412 B15744.105;44644 B15744.106;38546 B15744.107;44946 B15744.108;41592 B15744.109;45370 B15744.110;41641 B15744.111;45484 B15744.112;42956 B15744.113;46272 B15744.114;45315 B15744.162;45526 B15744.116;46236 B15744.117;46306 B15744.118;46409 B15744.119;46584 B15744.120;46736 B15744.121;46832 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13668 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1082011) 33554432, degreeTerms% "13668 1;13673 -1;23056 -1;23990 -1;29323 -1;33984 -1;31501 -1;34118 -1;39088 -1;40111 -1;29545 -1;34160 -1;36078 -1;40156 -1;39570 -1;40663 -1;44442 -1;44644 -1;38602 -1;44946 -1;41615 -1;45370 -1;45299 -1;45484 -1;46202 -1;46272 -1;41703 -1;45526 -1;43000 -1;46306 -1;46427 -1;46584 -1;46760 -1;46832 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13673 B15744.123;23056 B15744.152;23990 B15744.92;29323 B15744.125;33984 B15744.94;31501 B15744.141;34118 B15744.96;39088 B15744.127;40111 B15744.98;29545 B15744.153;34160 B15744.100;36078 B15744.129;40156 B15744.102;39570 B15744.143;40663 B15744.104;44442 B15744.131;44644 B15744.106;38602 B15744.149;44946 B15744.108;41615 B15744.159;45370 B15744.110;45299 B15744.145;45484 B15744.112;46202 B15744.160;46272 B15744.114;41703 B15744.151;45526 B15744.116;43000 B15744.137;46306 B15744.118;46427 B15744.147;46584 B15744.120;46760 B15744.139;46832 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13668 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-606239) 33554432, degreeTerms% "13668 1;13672 -1;25926 -1;29271 -1;29323 -1;33984 -1;33248 -1;36036 -1;39088 -1;40111 -1;33253 -1;39046 -1;36078 -1;40156 -1;44187 -1;44412 -1;44442 -1;44644 -1;37403 -1;41592 -1;41615 -1;45370 -1;42154 -1;42956 -1;46202 -1;46272 -1;42160 -1;46236 -1;43000 -1;46306 -1;46636 -1;46736 -1;46760 -1;46832 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13672 B15744.123;25926 B15744.124;29271 B15744.93;29323 B15744.125;33984 B15744.94;33248 B15744.126;36036 B15744.97;39088 B15744.127;40111 B15744.98;33253 B15744.128;39046 B15744.101;36078 B15744.129;40156 B15744.102;44187 B15744.130;44412 B15744.105;44442 B15744.131;44644 B15744.106;37403 B15744.132;41592 B15744.109;41615 B15744.159;45370 B15744.110;42154 B15744.134;42956 B15744.113;46202 B15744.160;46272 B15744.114;42160 B15744.136;46236 B15744.117;43000 B15744.137;46306 B15744.118;46636 B15744.138;46736 B15744.121;46760 B15744.139;46832 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13668 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1046365) 33554432, degreeTerms% "13668 1;13671 -1;26885 -1;29504 -1;31501 -1;34118 -1;33248 -1;36036 -1;39088 -1;40111 -1;38730 -1;39528 -1;39570 -1;40663 -1;44187 -1;44412 -1;44442 -1;44644 -1;39501 -1;41641 -1;45299 -1;45484 -1;42154 -1;42956 -1;46202 -1;46272 -1;46373 -1;46409 -1;46427 -1;46584 -1;46636 -1;46736 -1;46760 -1;46832 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13671 B15744.123;26885 B15744.140;29504 B15744.95;31501 B15744.141;34118 B15744.96;33248 B15744.126;36036 B15744.97;39088 B15744.127;40111 B15744.98;38730 B15744.142;39528 B15744.103;39570 B15744.143;40663 B15744.104;44187 B15744.130;44412 B15744.105;44442 B15744.131;44644 B15744.106;39501 B15744.144;41641 B15744.111;45299 B15744.145;45484 B15744.112;42154 B15744.134;42956 B15744.113;46202 B15744.160;46272 B15744.114;46373 B15744.146;46409 B15744.119;46427 B15744.147;46584 B15744.120;46636 B15744.138;46736 B15744.121;46760 B15744.139;46832 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13668 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-344007) 16777216, degreeTerms% "13668 1;13670 -1;26847 -1;31475 -1;29545 -1;34160 -1;33253 -1;39046 -1;36078 -1;40156 -1;38730 -1;39528 -1;39570 -1;40663 -1;44187 -1;44412 -1;44442 -1;44644 -1;39457 -1;45315 -1;41703 -1;45526 -1;42160 -1;46236 -1;43000 -1;46306 -1;46373 -1;46409 -1;46427 -1;46584 -1;46636 -1;46736 -1;46760 -1;46832 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13670 B15744.123;26847 B15744.154;31475 B15744.161;29545 B15744.153;34160 B15744.100;33253 B15744.128;39046 B15744.101;36078 B15744.129;40156 B15744.102;38730 B15744.142;39528 B15744.103;39570 B15744.143;40663 B15744.104;44187 B15744.130;44412 B15744.105;44442 B15744.131;44644 B15744.106;39457 B15744.150;45315 B15744.162;41703 B15744.151;45526 B15744.116;42160 B15744.136;46236 B15744.117;43000 B15744.137;46306 B15744.118;46373 B15744.146;46409 B15744.119;46427 B15744.147;46584 B15744.120;46636 B15744.138;46736 B15744.121;46760 B15744.139;46832 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13668 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1525343) 67108864, degreeTerms% "13668 1;13669 -1;36801 -1;38546 -1;38602 -1;44946 -1;37403 -1;41592 -1;41615 -1;45370 -1;39501 -1;41641 -1;45299 -1;45484 -1;42154 -1;42956 -1;46202 -1;46272 -1;39457 -1;45315 -1;41703 -1;45526 -1;42160 -1;46236 -1;43000 -1;46306 -1;46373 -1;46409 -1;46427 -1;46584 -1;46636 -1;46736 -1;46760 -1;46832 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13669 B15744.123;36801 B15744.148;38546 B15744.107;38602 B15744.149;44946 B15744.108;37403 B15744.132;41592 B15744.109;41615 B15744.159;45370 B15744.110;39501 B15744.144;41641 B15744.111;45299 B15744.145;45484 B15744.112;42154 B15744.134;42956 B15744.113;46202 B15744.160;46272 B15744.114;39457 B15744.150;45315 B15744.162;41703 B15744.151;45526 B15744.116;42160 B15744.136;46236 B15744.117;43000 B15744.137;46306 B15744.118;46373 B15744.146;46409 B15744.119;46427 B15744.147;46584 B15744.120;46636 B15744.138;46736 B15744.121;46760 B15744.139;46832 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13675 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-41771) 4194304, degreeTerms% "13675 1;13681 -1;23023 -1;23991 -1;29272 -1;33986 -1;29505 -1;34120 -1;36035 -1;40112 -1;31486 -1;34169 -1;39048 -1;40158 -1;39541 -1;40673 -1;44413 -1;44645 -1;38533 -1;44934 -1;41589 -1;45371 -1;41638 -1;45485 -1;42954 -1;46273 -1;45338 -1;45534 -1;46237 -1;46307 -1;46410 -1;46585 -1;46737 -1;46833 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13681 B15744.123;23023 B15744.91;23991 B15744.92;29272 B15744.93;33986 B15744.94;29505 B15744.95;34120 B15744.96;36035 B15744.97;40112 B15744.98;31486 B15744.161;34169 B15744.100;39048 B15744.101;40158 B15744.102;39541 B15744.103;40673 B15744.104;44413 B15744.105;44645 B15744.106;38533 B15744.107;44934 B15744.108;41589 B15744.109;45371 B15744.110;41638 B15744.111;45485 B15744.112;42954 B15744.113;46273 B15744.114;45338 B15744.162;45534 B15744.116;46237 B15744.117;46307 B15744.118;46410 B15744.157;46585 B15744.158;46737 B15744.121;46833 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13675 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1390029) 67108864, degreeTerms% "13675 1;13680 -1;23057 -1;23991 -1;29324 -1;33986 -1;31502 -1;34120 -1;39089 -1;40112 -1;29564 -1;34169 -1;36080 -1;40158 -1;39578 -1;40673 -1;44443 -1;44645 -1;38585 -1;44934 -1;41613 -1;45371 -1;45298 -1;45485 -1;46201 -1;46273 -1;41720 -1;45534 -1;43003 -1;46307 -1;46436 -1;46585 -1;46761 -1;46833 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13680 B15744.123;23057 B15744.152;23991 B15744.92;29324 B15744.125;33986 B15744.94;31502 B15744.141;34120 B15744.96;39089 B15744.127;40112 B15744.98;29564 B15744.153;34169 B15744.100;36080 B15744.129;40158 B15744.102;39578 B15744.143;40673 B15744.104;44443 B15744.131;44645 B15744.106;38585 B15744.149;44934 B15744.108;41613 B15744.159;45371 B15744.110;45298 B15744.145;45485 B15744.112;46201 B15744.160;46273 B15744.114;41720 B15744.151;45534 B15744.116;43003 B15744.137;46307 B15744.118;46436 B15744.147;46585 B15744.158;46761 B15744.139;46833 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13675 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-88773) 16777216, degreeTerms% "13675 1;13679 -1;25927 -1;29272 -1;29324 -1;33986 -1;33247 -1;36035 -1;39089 -1;40112 -1;33259 -1;39048 -1;36080 -1;40158 -1;44188 -1;44413 -1;44443 -1;44645 -1;37399 -1;41589 -1;41613 -1;45371 -1;42152 -1;42954 -1;46201 -1;46273 -1;42166 -1;46237 -1;43003 -1;46307 -1;46637 -1;46737 -1;46761 -1;46833 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13679 B15744.123;25927 B15744.124;29272 B15744.93;29324 B15744.125;33986 B15744.94;33247 B15744.126;36035 B15744.97;39089 B15744.127;40112 B15744.98;33259 B15744.128;39048 B15744.101;36080 B15744.129;40158 B15744.102;44188 B15744.130;44413 B15744.105;44443 B15744.131;44645 B15744.106;37399 B15744.132;41589 B15744.109;41613 B15744.159;45371 B15744.110;42152 B15744.134;42954 B15744.113;46201 B15744.160;46273 B15744.114;42166 B15744.136;46237 B15744.117;43003 B15744.137;46307 B15744.118;46637 B15744.138;46737 B15744.121;46761 B15744.139;46833 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13675 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-62405) 8388608, degreeTerms% "13675 1;13678 -1;26886 -1;29505 -1;31502 -1;34120 -1;33247 -1;36035 -1;39089 -1;40112 -1;38736 -1;39541 -1;39578 -1;40673 -1;44188 -1;44413 -1;44443 -1;44645 -1;39481 -1;41638 -1;45298 -1;45485 -1;42152 -1;42954 -1;46201 -1;46273 -1;46380 -1;46410 -1;46436 -1;46585 -1;46637 -1;46737 -1;46761 -1;46833 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13678 B15744.123;26886 B15744.140;29505 B15744.95;31502 B15744.141;34120 B15744.96;33247 B15744.126;36035 B15744.97;39089 B15744.127;40112 B15744.98;38736 B15744.142;39541 B15744.103;39578 B15744.143;40673 B15744.104;44188 B15744.130;44413 B15744.105;44443 B15744.131;44645 B15744.106;39481 B15744.144;41638 B15744.111;45298 B15744.145;45485 B15744.112;42152 B15744.134;42954 B15744.113;46201 B15744.160;46273 B15744.114;46380 B15744.146;46410 B15744.157;46436 B15744.147;46585 B15744.158;46637 B15744.138;46737 B15744.121;46761 B15744.139;46833 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13675 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-53919) 33554432, degreeTerms% "13675 1;13677 -1;26900 -1;31486 -1;29564 -1;34169 -1;33259 -1;39048 -1;36080 -1;40158 -1;38736 -1;39541 -1;39578 -1;40673 -1;44188 -1;44413 -1;44443 -1;44645 -1;39491 -1;45338 -1;41720 -1;45534 -1;42166 -1;46237 -1;43003 -1;46307 -1;46380 -1;46410 -1;46436 -1;46585 -1;46637 -1;46737 -1;46761 -1;46833 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13677 B15744.123;26900 B15744.154;31486 B15744.161;29564 B15744.153;34169 B15744.100;33259 B15744.128;39048 B15744.101;36080 B15744.129;40158 B15744.102;38736 B15744.142;39541 B15744.103;39578 B15744.143;40673 B15744.104;44188 B15744.130;44413 B15744.105;44443 B15744.131;44645 B15744.106;39491 B15744.150;45338 B15744.162;41720 B15744.151;45534 B15744.116;42166 B15744.136;46237 B15744.117;43003 B15744.137;46307 B15744.118;46380 B15744.146;46410 B15744.157;46436 B15744.147;46585 B15744.158;46637 B15744.138;46737 B15744.121;46761 B15744.139;46833 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13675 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-193209) 67108864, degreeTerms% "13675 1;13676 -1;36782 -1;38533 -1;38585 -1;44934 -1;37399 -1;41589 -1;41613 -1;45371 -1;39481 -1;41638 -1;45298 -1;45485 -1;42152 -1;42954 -1;46201 -1;46273 -1;39491 -1;45338 -1;41720 -1;45534 -1;42166 -1;46237 -1;43003 -1;46307 -1;46380 -1;46410 -1;46436 -1;46585 -1;46637 -1;46737 -1;46761 -1;46833 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13676 B15744.123;36782 B15744.148;38533 B15744.107;38585 B15744.149;44934 B15744.108;37399 B15744.132;41589 B15744.109;41613 B15744.159;45371 B15744.110;39481 B15744.144;41638 B15744.111;45298 B15744.145;45485 B15744.112;42152 B15744.134;42954 B15744.113;46201 B15744.160;46273 B15744.114;39491 B15744.150;45338 B15744.162;41720 B15744.151;45534 B15744.116;42166 B15744.136;46237 B15744.117;43003 B15744.137;46307 B15744.118;46380 B15744.146;46410 B15744.157;46436 B15744.147;46585 B15744.158;46637 B15744.138;46737 B15744.121;46761 B15744.139;46833 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13682 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-72467) 16777216, degreeTerms% "13682 1;13686 -1;23025 -1;23992 -1;29274 -1;33987 -1;29511 -1;34122 -2;36038 -1;40113 -2;31487 -1;39049 -1;39543 -1;40674 -1;44414 -1;44646 -1;38551 -1;44947 -1;41590 -1;45372 -1;41646 -1;45488 -2;42958 -1;46275 -2;45304 -1;46204 -1;46415 -1;46589 -1;46738 -1;46834 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13686 B15744.90;23025 B15744.91;23992 B15744.92;29274 B15744.93;33987 B15744.94;29511 B15744.95;34122 B15744.96;36038 B15744.97;40113 B15744.98;31487 B15744.99;34122 B15744.100;39049 B15744.101;40113 B15744.102;39543 B15744.103;40674 B15744.104;44414 B15744.105;44646 B15744.106;38551 B15744.107;44947 B15744.108;41590 B15744.155;45372 B15744.110;41646 B15744.111;45488 B15744.112;42958 B15744.113;46275 B15744.114;45304 B15744.115;45488 B15744.116;46204 B15744.163;46275 B15744.118;46415 B15744.157;46589 B15744.158;46738 B15744.121;46834 B15744.122"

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
  DegreeReuse.fromVerified 4 ⟨6011, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13682 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-72467) 16777216, degreeTerms% "13682 1;13686 -1;23025 -1;23992 -1;29274 -1;33987 -1;31487 -1;34122 -2;39049 -1;40113 -2;29511 -1;36038 -1;39543 -1;40674 -1;44414 -1;44646 -1;38551 -1;44947 -1;41590 -1;45372 -1;45304 -1;45488 -2;46204 -1;46275 -2;41646 -1;42958 -1;46415 -1;46589 -1;46738 -1;46834 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13686 B15744.90;23025 B15744.91;23992 B15744.92;29274 B15744.93;33987 B15744.94;29511 B15744.95;34122 B15744.96;36038 B15744.97;40113 B15744.98;31487 B15744.99;34122 B15744.100;39049 B15744.101;40113 B15744.102;39543 B15744.103;40674 B15744.104;44414 B15744.105;44646 B15744.106;38551 B15744.107;44947 B15744.108;41590 B15744.155;45372 B15744.110;41646 B15744.111;45488 B15744.112;42958 B15744.113;46275 B15744.114;45304 B15744.115;45488 B15744.116;46204 B15744.163;46275 B15744.118;46415 B15744.157;46589 B15744.158;46738 B15744.121;46834 B15744.122"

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

end EN.Certificate.ReplayDegreeRows.Rows15920
end
