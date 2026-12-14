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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14976
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P023
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P043
public import ENReplay.Keys.P045
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P058
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072
public import ENReplay.Keys.P073
public import ENReplay.Keys.P074
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948
public import ENReplay.Keys.P059
public import ENReplay.Keys.P065
public import ENReplay.Keys.P068
public import ENReplay.Keys.P049

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows14976

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12696 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1084715) 67108864, degreeTerms% "12696 1;12700 -1;22300 -1;25412 -1;28402 -1;32804 -1;23754 -1;32817 -1;33270 -1;38773 -1;32274 -1;35318 -1;38854 -1;39386 -1;43887 -1;43998 -1;44204 -1;44258 -1;28810 -1;35312 -1;38575 -1;44003 -1;33627 -1;39392 -1;40440 -1;44261 -1;41009 -1;41601 -1;45326 -1;45386 -1;45221 -1;45391 -1;45541 -1;45617 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12700 B14976.0;22300 B14976.1;25412 B14976.2;28402 B14976.3;32804 B14976.4;23754 B14976.5;32817 B14976.6;33270 B14976.7;38773 B14976.8;32274 B14976.9;35318 B14976.10;38854 B14976.11;39386 B14976.12;43887 B14976.13;43998 B14976.14;44204 B14976.15;44258 B14976.16;28810 B14976.17;35312 B14976.18;38575 B14976.19;44003 B14976.20;33627 B14976.21;39392 B14976.22;40440 B14976.23;44261 B14976.24;41009 B14976.25;41601 B14976.26;45326 B14976.27;45386 B14976.28;45221 B14976.29;45391 B14976.30;45541 B14976.31;45617 B14976.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12696 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-126893) 8388608, degreeTerms% "12696 1;12699 -1;22769 -1;28377 -1;29021 -1;33249 -1;23754 -1;32817 -1;33270 -1;38773 -1;38160 -1;38553 -1;39237 -1;40427 -1;43887 -1;43998 -1;44204 -1;44258 -1;31423 -1;38844 -1;39206 -1;44191 -1;33627 -1;39392 -1;40440 -1;44261 -1;45145 -1;45331 -1;45448 -1;45538 -1;45221 -1;45391 -1;45541 -1;45617 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12699 B14976.0;22769 B14976.33;28377 B14976.34;29021 B14976.35;33249 B14976.36;23754 B14976.5;32817 B14976.6;33270 B14976.7;38773 B14976.8;38160 B14976.37;38553 B14976.38;39237 B14976.39;40427 B14976.40;43887 B14976.13;43998 B14976.14;44204 B14976.15;44258 B14976.16;31423 B14976.41;38844 B14976.42;39206 B14976.43;44191 B14976.44;33627 B14976.21;39392 B14976.22;40440 B14976.23;44261 B14976.24;45145 B14976.45;45331 B14976.46;45448 B14976.47;45538 B14976.48;45221 B14976.29;45391 B14976.30;45541 B14976.31;45617 B14976.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12696 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1137721) 33554432, degreeTerms% "12696 1;12698 -1;26723 -1;28799 -1;31454 -1;33613 -1;32274 -1;35318 -1;38854 -1;39386 -1;38160 -1;38553 -1;39237 -1;40427 -1;43887 -1;43998 -1;44204 -1;44258 -1;38883 -1;41035 -1;45147 -1;45214 -1;41009 -1;41601 -1;45326 -1;45386 -1;45145 -1;45331 -1;45448 -1;45538 -1;45221 -1;45391 -1;45541 -1;45617 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12698 B14976.0;26723 B14976.49;28799 B14976.50;31454 B14976.51;33613 B14976.52;32274 B14976.9;35318 B14976.10;38854 B14976.11;39386 B14976.12;38160 B14976.37;38553 B14976.38;39237 B14976.39;40427 B14976.40;43887 B14976.13;43998 B14976.14;44204 B14976.15;44258 B14976.16;38883 B14976.53;41035 B14976.54;45147 B14976.55;45214 B14976.56;41009 B14976.25;41601 B14976.26;45326 B14976.27;45386 B14976.28;45145 B14976.45;45331 B14976.46;45448 B14976.47;45538 B14976.48;45221 B14976.29;45391 B14976.30;45541 B14976.31;45617 B14976.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12696 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3843395) 67108864, degreeTerms% "12696 1;12697 -1;26764 -1;32292 -1;38171 -1;43891 -1;28810 -1;35312 -1;38575 -1;44003 -1;31423 -1;38844 -1;39206 -1;44191 -1;33627 -1;39392 -1;40440 -1;44261 -1;38883 -1;41035 -1;45147 -1;45214 -1;41009 -1;41601 -1;45326 -1;45386 -1;45145 -1;45331 -1;45448 -1;45538 -1;45221 -1;45391 -1;45541 -1;45617 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12697 B14976.0;26764 B14976.57;32292 B14976.58;38171 B14976.59;43891 B14976.60;28810 B14976.17;35312 B14976.18;38575 B14976.19;44003 B14976.20;31423 B14976.41;38844 B14976.42;39206 B14976.43;44191 B14976.44;33627 B14976.21;39392 B14976.22;40440 B14976.23;44261 B14976.24;38883 B14976.53;41035 B14976.54;45147 B14976.55;45214 B14976.56;41009 B14976.25;41601 B14976.26;45326 B14976.27;45386 B14976.28;45145 B14976.45;45331 B14976.46;45448 B14976.47;45538 B14976.48;45221 B14976.29;45391 B14976.30;45541 B14976.31;45617 B14976.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12703 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-710163) 67108864, degreeTerms% "12703 1;12709 -1;22297 -1;23751 -1;25415 -1;32806 -1;28373 -1;33247 -1;32826 -1;38775 -1;28800 -1;33614 -1;35322 -1;39390 -1;38550 -1;40425 -1;44000 -1;44259 -1;32294 -1;43898 -1;35333 -1;44010 -1;38841 -1;44188 -1;39402 -1;44269 -1;41039 -1;45216 -1;41628 -1;45388 -1;45337 -1;45539 -1;45397 -1;45618 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12709 B14976.0;22297 B14976.61;23751 B14976.62;25415 B14976.2;32806 B14976.4;28373 B14976.34;33247 B14976.36;32826 B14976.6;38775 B14976.8;28800 B14976.50;33614 B14976.52;35322 B14976.10;39390 B14976.12;38550 B14976.38;40425 B14976.40;44000 B14976.14;44259 B14976.16;32294 B14976.58;43898 B14976.60;35333 B14976.18;44010 B14976.20;38841 B14976.42;44188 B14976.44;39402 B14976.22;44269 B14976.24;41039 B14976.54;45216 B14976.56;41628 B14976.63;45388 B14976.28;45337 B14976.46;45539 B14976.48;45397 B14976.30;45618 B14976.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12703 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1272587) 67108864, degreeTerms% "12703 1;12708 -1;22798 -1;23751 -1;28428 -1;32806 -1;29015 -1;33247 -1;33279 -1;38775 -1;31455 -1;33614 -1;38858 -1;39390 -1;39234 -1;40425 -1;44207 -1;44259 -1;38177 -1;43898 -1;38583 -1;44010 -1;39203 -1;44188 -1;40447 -1;44269 -1;45149 -1;45216 -1;45328 -1;45388 -1;45449 -1;45539 -1;45547 -1;45618 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12708 B14976.0;22798 B14976.64;23751 B14976.62;28428 B14976.3;32806 B14976.4;29015 B14976.35;33247 B14976.36;33279 B14976.7;38775 B14976.8;31455 B14976.51;33614 B14976.52;38858 B14976.11;39390 B14976.12;39234 B14976.39;40425 B14976.40;44207 B14976.15;44259 B14976.16;38177 B14976.59;43898 B14976.60;38583 B14976.19;44010 B14976.20;39203 B14976.43;44188 B14976.44;40447 B14976.23;44269 B14976.24;45149 B14976.55;45216 B14976.56;45328 B14976.27;45388 B14976.28;45449 B14976.47;45539 B14976.48;45547 B14976.31;45618 B14976.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12703 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1359427) 67108864, degreeTerms% "12703 1;12707 -1;22312 -1;25415 -1;28428 -1;32806 -1;23761 -1;32826 -1;33279 -1;38775 -1;32314 -1;35322 -1;38858 -1;39390 -1;43888 -1;44000 -1;44207 -1;44259 -1;28836 -1;35333 -1;38583 -1;44010 -1;33636 -1;39402 -1;40447 -1;44269 -1;41054 -1;41628 -1;45328 -1;45388 -1;45248 -1;45397 -1;45547 -1;45618 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12707 B14976.0;22312 B14976.1;25415 B14976.2;28428 B14976.3;32806 B14976.4;23761 B14976.5;32826 B14976.6;33279 B14976.7;38775 B14976.8;32314 B14976.9;35322 B14976.10;38858 B14976.11;39390 B14976.12;43888 B14976.13;44000 B14976.14;44207 B14976.15;44259 B14976.16;28836 B14976.17;35333 B14976.18;38583 B14976.19;44010 B14976.20;33636 B14976.21;39402 B14976.22;40447 B14976.23;44269 B14976.24;41054 B14976.25;41628 B14976.63;45328 B14976.27;45388 B14976.28;45248 B14976.29;45397 B14976.30;45547 B14976.31;45618 B14976.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12703 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-615087) 67108864, degreeTerms% "12703 1;12706 -1;22765 -1;28373 -1;29015 -1;33247 -1;23761 -1;32826 -1;33279 -1;38775 -1;38147 -1;38550 -1;39234 -1;40425 -1;43888 -1;44000 -1;44207 -1;44259 -1;31420 -1;38841 -1;39203 -1;44188 -1;33636 -1;39402 -1;40447 -1;44269 -1;45168 -1;45337 -1;45449 -1;45539 -1;45248 -1;45397 -1;45547 -1;45618 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12706 B14976.0;22765 B14976.33;28373 B14976.34;29015 B14976.35;33247 B14976.36;23761 B14976.5;32826 B14976.6;33279 B14976.7;38775 B14976.8;38147 B14976.37;38550 B14976.38;39234 B14976.39;40425 B14976.40;43888 B14976.13;44000 B14976.14;44207 B14976.15;44259 B14976.16;31420 B14976.41;38841 B14976.42;39203 B14976.43;44188 B14976.44;33636 B14976.21;39402 B14976.22;40447 B14976.23;44269 B14976.24;45168 B14976.65;45337 B14976.46;45449 B14976.47;45539 B14976.48;45248 B14976.29;45397 B14976.30;45547 B14976.31;45618 B14976.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12703 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-829141) 67108864, degreeTerms% "12703 1;12705 -1;26732 -1;28800 -1;31455 -1;33614 -1;32314 -1;35322 -1;38858 -1;39390 -1;38147 -1;38550 -1;39234 -1;40425 -1;43888 -1;44000 -1;44207 -1;44259 -1;38892 -1;41039 -1;45149 -1;45216 -1;41054 -1;41628 -1;45328 -1;45388 -1;45168 -1;45337 -1;45449 -1;45539 -1;45248 -1;45397 -1;45547 -1;45618 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12705 B14976.0;26732 B14976.49;28800 B14976.50;31455 B14976.51;33614 B14976.52;32314 B14976.9;35322 B14976.10;38858 B14976.11;39390 B14976.12;38147 B14976.37;38550 B14976.38;39234 B14976.39;40425 B14976.40;43888 B14976.13;44000 B14976.14;44207 B14976.15;44259 B14976.16;38892 B14976.53;41039 B14976.54;45149 B14976.55;45216 B14976.56;41054 B14976.25;41628 B14976.63;45328 B14976.27;45388 B14976.28;45168 B14976.65;45337 B14976.46;45449 B14976.47;45539 B14976.48;45248 B14976.29;45397 B14976.30;45547 B14976.31;45618 B14976.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12703 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1114757) 67108864, degreeTerms% "12703 1;12704 -1;26768 -1;32294 -1;38177 -1;43898 -1;28836 -1;35333 -1;38583 -1;44010 -1;31420 -1;38841 -1;39203 -1;44188 -1;33636 -1;39402 -1;40447 -1;44269 -1;38892 -1;41039 -1;45149 -1;45216 -1;41054 -1;41628 -1;45328 -1;45388 -1;45168 -1;45337 -1;45449 -1;45539 -1;45248 -1;45397 -1;45547 -1;45618 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12704 B14976.0;26768 B14976.57;32294 B14976.58;38177 B14976.59;43898 B14976.60;28836 B14976.17;35333 B14976.18;38583 B14976.19;44010 B14976.20;31420 B14976.41;38841 B14976.42;39203 B14976.43;44188 B14976.44;33636 B14976.21;39402 B14976.22;40447 B14976.23;44269 B14976.24;38892 B14976.53;41039 B14976.54;45149 B14976.55;45216 B14976.56;41054 B14976.25;41628 B14976.63;45328 B14976.27;45388 B14976.28;45168 B14976.65;45337 B14976.46;45449 B14976.47;45539 B14976.48;45248 B14976.29;45397 B14976.30;45547 B14976.31;45618 B14976.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12710 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1057135) 33554432, degreeTerms% "12710 1;12716 -1;22298 -1;23752 -1;25416 -1;32816 -1;28397 -1;33269 -1;32846 -1;38784 -1;28805 -1;33626 -1;35309 -1;39391 -1;38574 -1;40439 -1;44002 -1;44260 -1;32265 -1;43912 -1;35325 -1;44026 -1;38866 -1;44222 -1;39421 -1;44290 -1;41004 -1;45217 -1;41595 -1;45389 -1;45343 -1;45540 -1;45403 -1;45619 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12716 B14976.0;22298 B14976.61;23752 B14976.62;25416 B14976.2;32816 B14976.4;28397 B14976.34;33269 B14976.36;32846 B14976.6;38784 B14976.8;28805 B14976.50;33626 B14976.52;35309 B14976.10;39391 B14976.12;38574 B14976.38;40439 B14976.40;44002 B14976.14;44260 B14976.16;32265 B14976.58;43912 B14976.60;35325 B14976.18;44026 B14976.20;38866 B14976.66;44222 B14976.67;39421 B14976.22;44290 B14976.24;41004 B14976.54;45217 B14976.56;41595 B14976.63;45389 B14976.28;45343 B14976.46;45540 B14976.48;45403 B14976.30;45619 B14976.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12710 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-890469) 67108864, degreeTerms% "12710 1;12715 -1;22799 -1;23752 -1;28432 -1;32816 -1;29037 -1;33269 -1;33304 -1;38784 -1;31458 -1;33626 -1;38859 -1;39391 -1;39246 -1;40439 -1;44208 -1;44260 -1;38176 -1;43912 -1;38607 -1;44026 -1;39264 -1;44222 -1;40464 -1;44290 -1;45140 -1;45217 -1;45329 -1;45389 -1;45450 -1;45540 -1;45558 -1;45619 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12715 B14976.0;22799 B14976.64;23752 B14976.62;28432 B14976.3;32816 B14976.4;29037 B14976.68;33269 B14976.36;33304 B14976.7;38784 B14976.8;31458 B14976.51;33626 B14976.52;38859 B14976.11;39391 B14976.12;39246 B14976.39;40439 B14976.40;44208 B14976.15;44260 B14976.16;38176 B14976.69;43912 B14976.60;38607 B14976.19;44026 B14976.20;39264 B14976.43;44222 B14976.67;40464 B14976.23;44290 B14976.24;45140 B14976.70;45217 B14976.56;45329 B14976.27;45389 B14976.28;45450 B14976.47;45540 B14976.48;45558 B14976.31;45619 B14976.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12710 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-190589) 16777216, degreeTerms% "12710 1;12714 -1;22323 -1;25416 -1;28432 -1;32816 -1;23773 -1;32846 -1;33304 -1;38784 -1;32325 -1;35309 -1;38859 -1;39391 -1;43890 -1;44002 -1;44208 -1;44260 -1;28820 -1;35325 -1;38607 -1;44026 -1;33652 -1;39421 -1;40464 -1;44290 -1;41042 -1;41595 -1;45329 -1;45389 -1;45256 -1;45403 -1;45558 -1;45619 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12714 B14976.0;22323 B14976.1;25416 B14976.2;28432 B14976.3;32816 B14976.4;23773 B14976.5;32846 B14976.6;33304 B14976.7;38784 B14976.8;32325 B14976.9;35309 B14976.10;38859 B14976.11;39391 B14976.12;43890 B14976.13;44002 B14976.14;44208 B14976.15;44260 B14976.16;28820 B14976.17;35325 B14976.18;38607 B14976.19;44026 B14976.20;33652 B14976.21;39421 B14976.22;40464 B14976.23;44290 B14976.24;41042 B14976.25;41595 B14976.63;45329 B14976.27;45389 B14976.28;45256 B14976.29;45403 B14976.30;45558 B14976.31;45619 B14976.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12710 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-958209) 67108864, degreeTerms% "12710 1;12713 -1;22806 -1;28397 -1;29037 -1;33269 -1;23773 -1;32846 -1;33304 -1;38784 -1;38170 -1;38574 -1;39246 -1;40439 -1;43890 -1;44002 -1;44208 -1;44260 -1;31463 -1;38866 -1;39264 -1;44222 -1;33652 -1;39421 -1;40464 -1;44290 -1;45150 -1;45343 -1;45450 -1;45540 -1;45256 -1;45403 -1;45558 -1;45619 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12713 B14976.0;22806 B14976.33;28397 B14976.34;29037 B14976.68;33269 B14976.36;23773 B14976.5;32846 B14976.6;33304 B14976.7;38784 B14976.8;38170 B14976.71;38574 B14976.38;39246 B14976.39;40439 B14976.40;43890 B14976.13;44002 B14976.14;44208 B14976.15;44260 B14976.16;31463 B14976.41;38866 B14976.66;39264 B14976.43;44222 B14976.67;33652 B14976.21;39421 B14976.22;40464 B14976.23;44290 B14976.24;45150 B14976.45;45343 B14976.46;45450 B14976.47;45540 B14976.48;45256 B14976.29;45403 B14976.30;45558 B14976.31;45619 B14976.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12710 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-472821) 33554432, degreeTerms% "12710 1;12712 -1;26763 -1;28805 -1;31458 -1;33626 -1;32325 -1;35309 -1;38859 -1;39391 -1;38170 -1;38574 -1;39246 -1;40439 -1;43890 -1;44002 -1;44208 -1;44260 -1;38875 -1;41004 -1;45140 -1;45217 -1;41042 -1;41595 -1;45329 -1;45389 -1;45150 -1;45343 -1;45450 -1;45540 -1;45256 -1;45403 -1;45558 -1;45619 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12712 B14976.0;26763 B14976.49;28805 B14976.50;31458 B14976.51;33626 B14976.52;32325 B14976.9;35309 B14976.10;38859 B14976.11;39391 B14976.12;38170 B14976.71;38574 B14976.38;39246 B14976.39;40439 B14976.40;43890 B14976.13;44002 B14976.14;44208 B14976.15;44260 B14976.16;38875 B14976.72;41004 B14976.54;45140 B14976.70;45217 B14976.56;41042 B14976.25;41595 B14976.63;45329 B14976.27;45389 B14976.28;45150 B14976.45;45343 B14976.46;45450 B14976.47;45540 B14976.48;45256 B14976.29;45403 B14976.30;45558 B14976.31;45619 B14976.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12710 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1221383) 67108864, degreeTerms% "12710 1;12711 -1;26718 -1;32265 -1;38176 -1;43912 -1;28820 -1;35325 -1;38607 -1;44026 -1;31463 -1;38866 -1;39264 -1;44222 -1;33652 -1;39421 -1;40464 -1;44290 -1;38875 -1;41004 -1;45140 -1;45217 -1;41042 -1;41595 -1;45329 -1;45389 -1;45150 -1;45343 -1;45450 -1;45540 -1;45256 -1;45403 -1;45558 -1;45619 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12711 B14976.0;26718 B14976.57;32265 B14976.58;38176 B14976.69;43912 B14976.60;28820 B14976.17;35325 B14976.18;38607 B14976.19;44026 B14976.20;31463 B14976.41;38866 B14976.66;39264 B14976.43;44222 B14976.67;33652 B14976.21;39421 B14976.22;40464 B14976.23;44290 B14976.24;38875 B14976.72;41004 B14976.54;45140 B14976.70;45217 B14976.56;41042 B14976.25;41595 B14976.63;45329 B14976.27;45389 B14976.28;45150 B14976.45;45343 B14976.46;45450 B14976.47;45540 B14976.48;45256 B14976.29;45403 B14976.30;45558 B14976.31;45619 B14976.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14976
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14992

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12717 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-956933) 16777216, degreeTerms% "12717 1;12723 -1;22301 -1;23755 -1;25420 -1;32819 -1;28403 -1;33272 -1;32848 -1;38786 -1;28811 -1;33629 -1;35315 -1;39394 -1;38576 -1;40441 -1;44004 -1;44262 -1;32270 -1;43914 -1;35328 -1;44028 -1;38868 -1;44224 -1;39425 -1;44292 -1;41014 -1;45222 -1;41606 -1;45392 -1;45345 -1;45542 -1;45405 -1;45620 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12723 B14976.0;22301 B14976.61;23755 B14976.62;25420 B14976.2;32819 B14976.4;28403 B14976.34;33272 B14976.36;32848 B14976.6;38786 B14976.8;28811 B14976.50;33629 B14976.52;35315 B14976.10;39394 B14976.12;38576 B14976.38;40441 B14976.40;44004 B14976.14;44262 B14976.16;32270 B14976.58;43914 B14976.60;35328 B14976.18;44028 B14976.20;38868 B14976.42;44224 B14976.44;39425 B14976.22;44292 B14976.24;41014 B14976.54;45222 B14976.56;41606 B14976.63;45392 B14976.28;45345 B14976.46;45542 B14976.48;45405 B14976.30;45620 B14976.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12717 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1151727) 16777216, degreeTerms% "12717 1;12722 -1;22777 -1;23755 -1;28422 -1;32819 -1;29028 -1;33272 -1;33301 -1;38786 -1;31440 -1;33629 -1;38860 -1;39394 -1;39225 -1;40441 -1;44209 -1;44262 -1;38150 -1;43914 -1;38598 -1;44028 -1;39255 -1;44224 -1;40459 -1;44292 -1;45148 -1;45222 -1;45332 -1;45392 -1;45451 -1;45542 -1;45559 -1;45620 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12722 B14976.0;22777 B14976.64;23755 B14976.62;28422 B14976.3;32819 B14976.4;29028 B14976.68;33272 B14976.36;33301 B14976.7;38786 B14976.8;31440 B14976.51;33629 B14976.52;38860 B14976.11;39394 B14976.12;39225 B14976.39;40441 B14976.40;44209 B14976.15;44262 B14976.16;38150 B14976.69;43914 B14976.60;38598 B14976.19;44028 B14976.20;39255 B14976.43;44224 B14976.44;40459 B14976.23;44292 B14976.24;45148 B14976.70;45222 B14976.56;45332 B14976.27;45392 B14976.28;45451 B14976.47;45542 B14976.48;45559 B14976.31;45620 B14976.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12717 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1119341) 33554432, degreeTerms% "12717 1;12721 -1;22324 -1;25420 -1;28422 -1;32819 -1;23774 -1;32848 -1;33301 -1;38786 -1;32327 -1;35315 -1;38860 -1;39394 -1;43892 -1;44004 -1;44209 -1;44262 -1;28821 -1;35328 -1;38598 -1;44028 -1;33653 -1;39425 -1;40459 -1;44292 -1;41046 -1;41606 -1;45332 -1;45392 -1;45258 -1;45405 -1;45559 -1;45620 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12721 B14976.0;22324 B14976.1;25420 B14976.2;28422 B14976.3;32819 B14976.4;23774 B14976.5;32848 B14976.6;33301 B14976.7;38786 B14976.8;32327 B14976.9;35315 B14976.10;38860 B14976.11;39394 B14976.12;43892 B14976.13;44004 B14976.14;44209 B14976.15;44262 B14976.16;28821 B14976.17;35328 B14976.18;38598 B14976.19;44028 B14976.20;33653 B14976.21;39425 B14976.22;40459 B14976.23;44292 B14976.24;41046 B14976.25;41606 B14976.63;45332 B14976.27;45392 B14976.28;45258 B14976.29;45405 B14976.30;45559 B14976.31;45620 B14976.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12717 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1379785) 33554432, degreeTerms% "12717 1;12720 -1;22807 -1;28403 -1;29028 -1;33272 -1;23774 -1;32848 -1;33301 -1;38786 -1;38172 -1;38576 -1;39225 -1;40441 -1;43892 -1;44004 -1;44209 -1;44262 -1;31464 -1;38868 -1;39255 -1;44224 -1;33653 -1;39425 -1;40459 -1;44292 -1;45152 -1;45345 -1;45451 -1;45542 -1;45258 -1;45405 -1;45559 -1;45620 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12720 B14976.0;22807 B14976.33;28403 B14976.34;29028 B14976.68;33272 B14976.36;23774 B14976.5;32848 B14976.6;33301 B14976.7;38786 B14976.8;38172 B14976.71;38576 B14976.38;39225 B14976.39;40441 B14976.40;43892 B14976.13;44004 B14976.14;44209 B14976.15;44262 B14976.16;31464 B14976.41;38868 B14976.42;39255 B14976.43;44224 B14976.44;33653 B14976.21;39425 B14976.22;40459 B14976.23;44292 B14976.24;45152 B14976.45;45345 B14976.46;45451 B14976.47;45542 B14976.48;45258 B14976.29;45405 B14976.30;45559 B14976.31;45620 B14976.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12717 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1510241) 33554432, degreeTerms% "12717 1;12719 -1;26765 -1;28811 -1;31440 -1;33629 -1;32327 -1;35315 -1;38860 -1;39394 -1;38172 -1;38576 -1;39225 -1;40441 -1;43892 -1;44004 -1;44209 -1;44262 -1;38876 -1;41014 -1;45148 -1;45222 -1;41046 -1;41606 -1;45332 -1;45392 -1;45152 -1;45345 -1;45451 -1;45542 -1;45258 -1;45405 -1;45559 -1;45620 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12719 B14976.0;26765 B14976.49;28811 B14976.50;31440 B14976.51;33629 B14976.52;32327 B14976.9;35315 B14976.10;38860 B14976.11;39394 B14976.12;38172 B14976.71;38576 B14976.38;39225 B14976.39;40441 B14976.40;43892 B14976.13;44004 B14976.14;44209 B14976.15;44262 B14976.16;38876 B14976.72;41014 B14976.54;45148 B14976.70;45222 B14976.56;41046 B14976.25;41606 B14976.63;45332 B14976.27;45392 B14976.28;45152 B14976.45;45345 B14976.46;45451 B14976.47;45542 B14976.48;45258 B14976.29;45405 B14976.30;45559 B14976.31;45620 B14976.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12717 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1697247) 33554432, degreeTerms% "12717 1;12718 -1;26719 -1;32270 -1;38150 -1;43914 -1;28821 -1;35328 -1;38598 -1;44028 -1;31464 -1;38868 -1;39255 -1;44224 -1;33653 -1;39425 -1;40459 -1;44292 -1;38876 -1;41014 -1;45148 -1;45222 -1;41046 -1;41606 -1;45332 -1;45392 -1;45152 -1;45345 -1;45451 -1;45542 -1;45258 -1;45405 -1;45559 -1;45620 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12718 B14976.0;26719 B14976.57;32270 B14976.58;38150 B14976.69;43914 B14976.60;28821 B14976.17;35328 B14976.18;38598 B14976.19;44028 B14976.20;31464 B14976.41;38868 B14976.42;39255 B14976.43;44224 B14976.44;33653 B14976.21;39425 B14976.22;40459 B14976.23;44292 B14976.24;38876 B14976.72;41014 B14976.54;45148 B14976.70;45222 B14976.56;41046 B14976.25;41606 B14976.63;45332 B14976.27;45392 B14976.28;45152 B14976.45;45345 B14976.46;45451 B14976.47;45542 B14976.48;45258 B14976.29;45405 B14976.30;45559 B14976.31;45620 B14976.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12724 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-344503) 33554432, degreeTerms% "12724 1;12727 -1;22303 -1;23758 -1;25418 -1;32821 -2;28404 -1;33276 -1;38787 -1;28807 -1;33630 -1;35311 -2;39395 -2;38580 -1;40444 -1;44006 -2;44265 -2;32273 -1;43894 -1;38861 -1;44212 -1;41008 -1;45223 -1;41599 -1;45393 -2;45333 -1;45544 -1;45621 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12727 B14976.73;22303 B14976.61;23758 B14976.62;25418 B14976.2;32821 B14976.4;28404 B14976.34;33276 B14976.36;32821 B14976.6;38787 B14976.8;28807 B14976.50;33630 B14976.52;35311 B14976.10;39395 B14976.12;38580 B14976.38;40444 B14976.40;44006 B14976.14;44265 B14976.16;32273 B14976.58;43894 B14976.60;35311 B14976.18;44006 B14976.20;38861 B14976.66;44212 B14976.67;39395 B14976.22;44265 B14976.24;41008 B14976.54;45223 B14976.56;41599 B14976.63;45393 B14976.28;45333 B14976.46;45544 B14976.48;45393 B14976.30;45621 B14976.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12724 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (374035) 67108864, degreeTerms% "12724 1;12726 -1;22801 -1;23758 -1;28404 -1;32821 -1;29038 -1;33276 -2;38787 -1;31459 -1;33630 -1;38861 -1;39395 -1;39250 -2;40444 -2;44212 -2;44265 -2;38174 -1;43894 -1;38580 -1;44006 -1;45142 -1;45223 -1;45333 -1;45393 -1;45452 -1;45544 -2;45621 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12726 B14976.73;22801 B14976.64;23758 B14976.62;28404 B14976.3;32821 B14976.4;29038 B14976.68;33276 B14976.36;33276 B14976.7;38787 B14976.8;31459 B14976.51;33630 B14976.52;38861 B14976.11;39395 B14976.12;39250 B14976.39;40444 B14976.40;44212 B14976.15;44265 B14976.16;38174 B14976.59;43894 B14976.60;38580 B14976.19;44006 B14976.20;39250 B14976.43;44212 B14976.67;40444 B14976.23;44265 B14976.24;45142 B14976.70;45223 B14976.56;45333 B14976.27;45393 B14976.28;45452 B14976.47;45544 B14976.48;45544 B14976.31;45621 B14976.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12724 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-344503) 33554432, degreeTerms% "12724 1;12727 -1;22303 -1;25418 -1;28404 -1;32821 -2;23758 -1;33276 -1;38787 -1;32273 -1;35311 -2;38861 -1;39395 -2;43894 -1;44006 -2;44212 -1;44265 -2;28807 -1;38580 -1;33630 -1;40444 -1;41008 -1;41599 -1;45333 -1;45393 -2;45223 -1;45544 -1;45621 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12727 B14976.73;22303 B14976.61;23758 B14976.62;25418 B14976.2;32821 B14976.4;28404 B14976.34;33276 B14976.36;32821 B14976.6;38787 B14976.8;28807 B14976.50;33630 B14976.52;35311 B14976.10;39395 B14976.12;38580 B14976.38;40444 B14976.40;44006 B14976.14;44265 B14976.16;32273 B14976.58;43894 B14976.60;35311 B14976.18;44006 B14976.20;38861 B14976.66;44212 B14976.67;39395 B14976.22;44265 B14976.24;41008 B14976.54;45223 B14976.56;41599 B14976.63;45393 B14976.28;45333 B14976.46;45544 B14976.48;45393 B14976.30;45621 B14976.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12724 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (374035) 67108864, degreeTerms% "12724 1;12726 -1;22801 -1;28404 -1;29038 -1;33276 -2;23758 -1;32821 -1;38787 -1;38174 -1;38580 -1;39250 -2;40444 -2;43894 -1;44006 -1;44212 -2;44265 -2;31459 -1;38861 -1;33630 -1;39395 -1;45142 -1;45333 -1;45452 -1;45544 -2;45223 -1;45393 -1;45621 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12726 B14976.73;22801 B14976.64;23758 B14976.62;28404 B14976.3;32821 B14976.4;29038 B14976.68;33276 B14976.36;33276 B14976.7;38787 B14976.8;31459 B14976.51;33630 B14976.52;38861 B14976.11;39395 B14976.12;39250 B14976.39;40444 B14976.40;44212 B14976.15;44265 B14976.16;38174 B14976.59;43894 B14976.60;38580 B14976.19;44006 B14976.20;39250 B14976.43;44212 B14976.67;40444 B14976.23;44265 B14976.24;45142 B14976.70;45223 B14976.56;45333 B14976.27;45393 B14976.28;45452 B14976.47;45544 B14976.48;45544 B14976.31;45621 B14976.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12724 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-189185) 67108864, degreeTerms% "12724 1;12725 -1;26724 -1;28807 -1;31459 -1;33630 -1;32273 -1;35311 -1;38861 -1;39395 -1;38174 -1;38580 -1;39250 -1;40444 -1;43894 -1;44006 -1;44212 -1;44265 -1;38878 -1;41008 -2;45142 -2;45223 -2;41599 -1;45333 -2;45393 -2;45452 -1;45544 -2;45621 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12725 B14976.73;26724 B14976.49;28807 B14976.50;31459 B14976.51;33630 B14976.52;32273 B14976.9;35311 B14976.10;38861 B14976.11;39395 B14976.12;38174 B14976.71;38580 B14976.38;39250 B14976.39;40444 B14976.40;43894 B14976.13;44006 B14976.14;44212 B14976.15;44265 B14976.16;38878 B14976.53;41008 B14976.54;45142 B14976.70;45223 B14976.56;41008 B14976.25;41599 B14976.63;45333 B14976.27;45393 B14976.28;45142 B14976.45;45333 B14976.46;45452 B14976.47;45544 B14976.48;45223 B14976.29;45393 B14976.30;45544 B14976.31;45621 B14976.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12724 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-189185) 67108864, degreeTerms% "12724 1;12725 -1;26724 -1;32273 -1;38174 -1;43894 -1;28807 -1;35311 -1;38580 -1;44006 -1;31459 -1;38861 -1;39250 -1;44212 -1;33630 -1;39395 -1;40444 -1;44265 -1;38878 -1;41008 -2;45142 -2;45223 -2;41599 -1;45333 -2;45393 -2;45452 -1;45544 -2;45621 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12725 B14976.73;26724 B14976.49;28807 B14976.50;31459 B14976.51;33630 B14976.52;32273 B14976.9;35311 B14976.10;38861 B14976.11;39395 B14976.12;38174 B14976.71;38580 B14976.38;39250 B14976.39;40444 B14976.40;43894 B14976.13;44006 B14976.14;44212 B14976.15;44265 B14976.16;38878 B14976.53;41008 B14976.54;45142 B14976.70;45223 B14976.56;41008 B14976.25;41599 B14976.63;45333 B14976.27;45393 B14976.28;45142 B14976.45;45333 B14976.46;45452 B14976.47;45544 B14976.48;45223 B14976.29;45393 B14976.30;45544 B14976.31;45621 B14976.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12728 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-963479) 67108864, degreeTerms% "12728 1;12734 -1;22304 -1;23759 -1;25421 -1;32823 -1;28400 -1;33274 -1;32839 -1;38789 -1;28808 -1;33631 -1;35314 -1;39399 -1;38577 -1;40442 -1;44008 -1;44266 -1;32275 -1;43905 -1;35329 -1;44017 -1;38861 -1;44212 -1;39416 -1;44279 -1;41012 -1;45225 -1;41604 -1;45395 -1;45341 -1;45545 -1;45401 -1;45622 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12734 B14976.0;22304 B14976.61;23759 B14976.62;25421 B14976.2;32823 B14976.4;28400 B14976.34;33274 B14976.36;32839 B14976.6;38789 B14976.8;28808 B14976.50;33631 B14976.52;35314 B14976.10;39399 B14976.12;38577 B14976.38;40442 B14976.40;44008 B14976.14;44266 B14976.16;32275 B14976.58;43905 B14976.60;35329 B14976.18;44017 B14976.20;38861 B14976.42;44212 B14976.44;39416 B14976.22;44279 B14976.24;41012 B14976.54;45225 B14976.56;41604 B14976.63;45395 B14976.28;45341 B14976.46;45545 B14976.48;45401 B14976.30;45622 B14976.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12728 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1147533) 67108864, degreeTerms% "12728 1;12733 -1;22802 -1;23759 -1;28431 -1;32823 -1;29029 -1;33274 -1;33294 -1;38789 -1;31460 -1;33631 -1;38865 -1;39399 -1;39247 -1;40442 -1;44215 -1;44266 -1;38179 -1;43905 -1;38593 -1;44017 -1;39229 -1;44212 -1;40456 -1;44279 -1;45144 -1;45225 -1;45335 -1;45395 -1;45453 -1;45545 -1;45553 -1;45622 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12733 B14976.0;22802 B14976.64;23759 B14976.62;28431 B14976.3;32823 B14976.4;29029 B14976.35;33274 B14976.36;33294 B14976.7;38789 B14976.8;31460 B14976.51;33631 B14976.52;38865 B14976.11;39399 B14976.12;39247 B14976.39;40442 B14976.40;44215 B14976.15;44266 B14976.16;38179 B14976.69;43905 B14976.60;38593 B14976.19;44017 B14976.20;39229 B14976.43;44212 B14976.44;40456 B14976.23;44279 B14976.24;45144 B14976.70;45225 B14976.56;45335 B14976.27;45395 B14976.28;45453 B14976.47;45545 B14976.48;45553 B14976.31;45622 B14976.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12728 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-771733) 67108864, degreeTerms% "12728 1;12732 -1;22318 -1;25421 -1;28431 -1;32823 -1;23768 -1;32839 -1;33294 -1;38789 -1;32313 -1;35314 -1;38865 -1;39399 -1;43895 -1;44008 -1;44215 -1;44266 -1;28824 -1;35329 -1;38593 -1;44017 -1;33648 -1;39416 -1;40456 -1;44279 -1;41048 -1;41604 -1;45335 -1;45395 -1;45253 -1;45401 -1;45553 -1;45622 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12732 B14976.0;22318 B14976.1;25421 B14976.2;28431 B14976.3;32823 B14976.4;23768 B14976.5;32839 B14976.6;33294 B14976.7;38789 B14976.8;32313 B14976.9;35314 B14976.10;38865 B14976.11;39399 B14976.12;43895 B14976.13;44008 B14976.14;44215 B14976.15;44266 B14976.16;28824 B14976.17;35329 B14976.18;38593 B14976.19;44017 B14976.20;33648 B14976.21;39416 B14976.22;40456 B14976.23;44279 B14976.24;41048 B14976.25;41604 B14976.63;45335 B14976.27;45395 B14976.28;45253 B14976.29;45401 B14976.30;45553 B14976.31;45622 B14976.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12728 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-510409) 33554432, degreeTerms% "12728 1;12731 -1;22779 -1;28400 -1;29029 -1;33274 -1;23768 -1;32839 -1;33294 -1;38789 -1;38154 -1;38577 -1;39247 -1;40442 -1;43895 -1;44008 -1;44215 -1;44266 -1;31441 -1;38861 -1;39229 -1;44212 -1;33648 -1;39416 -1;40456 -1;44279 -1;45156 -1;45341 -1;45453 -1;45545 -1;45253 -1;45401 -1;45553 -1;45622 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12731 B14976.0;22779 B14976.33;28400 B14976.34;29029 B14976.35;33274 B14976.36;23768 B14976.5;32839 B14976.6;33294 B14976.7;38789 B14976.8;38154 B14976.37;38577 B14976.38;39247 B14976.39;40442 B14976.40;43895 B14976.13;44008 B14976.14;44215 B14976.15;44266 B14976.16;31441 B14976.41;38861 B14976.42;39229 B14976.43;44212 B14976.44;33648 B14976.21;39416 B14976.22;40456 B14976.23;44279 B14976.24;45156 B14976.45;45341 B14976.46;45453 B14976.47;45545 B14976.48;45253 B14976.29;45401 B14976.30;45553 B14976.31;45622 B14976.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14992
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15008

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12728 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-493487) 33554432, degreeTerms% "12728 1;12730 -1;26733 -1;28808 -1;31460 -1;33631 -1;32313 -1;35314 -1;38865 -1;39399 -1;38154 -1;38577 -1;39247 -1;40442 -1;43895 -1;44008 -1;44215 -1;44266 -1;38879 -1;41012 -1;45144 -1;45225 -1;41048 -1;41604 -1;45335 -1;45395 -1;45156 -1;45341 -1;45453 -1;45545 -1;45253 -1;45401 -1;45553 -1;45622 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12730 B14976.0;26733 B14976.49;28808 B14976.50;31460 B14976.51;33631 B14976.52;32313 B14976.9;35314 B14976.10;38865 B14976.11;39399 B14976.12;38154 B14976.37;38577 B14976.38;39247 B14976.39;40442 B14976.40;43895 B14976.13;44008 B14976.14;44215 B14976.15;44266 B14976.16;38879 B14976.72;41012 B14976.54;45144 B14976.70;45225 B14976.56;41048 B14976.25;41604 B14976.63;45335 B14976.27;45395 B14976.28;45156 B14976.45;45341 B14976.46;45453 B14976.47;45545 B14976.48;45253 B14976.29;45401 B14976.30;45553 B14976.31;45622 B14976.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12728 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-461441) 33554432, degreeTerms% "12728 1;12729 -1;26726 -1;32275 -1;38179 -1;43905 -1;28824 -1;35329 -1;38593 -1;44017 -1;31441 -1;38861 -1;39229 -1;44212 -1;33648 -1;39416 -1;40456 -1;44279 -1;38879 -1;41012 -1;45144 -1;45225 -1;41048 -1;41604 -1;45335 -1;45395 -1;45156 -1;45341 -1;45453 -1;45545 -1;45253 -1;45401 -1;45553 -1;45622 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12729 B14976.0;26726 B14976.57;32275 B14976.58;38179 B14976.69;43905 B14976.60;28824 B14976.17;35329 B14976.18;38593 B14976.19;44017 B14976.20;31441 B14976.41;38861 B14976.42;39229 B14976.43;44212 B14976.44;33648 B14976.21;39416 B14976.22;40456 B14976.23;44279 B14976.24;38879 B14976.72;41012 B14976.54;45144 B14976.70;45225 B14976.56;41048 B14976.25;41604 B14976.63;45335 B14976.27;45395 B14976.28;45156 B14976.45;45341 B14976.46;45453 B14976.47;45545 B14976.48;45253 B14976.29;45401 B14976.30;45553 B14976.31;45622 B14976.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12735 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-703167) 67108864, degreeTerms% "12735 1;12741 -1;22316 -1;23765 -1;25426 -1;32837 -1;28430 -1;33290 -1;32851 -1;38794 -1;28838 -1;33647 -1;35342 -1;39415 -1;38589 -1;40453 -1;44015 -1;44276 -1;32310 -1;43917 -1;35339 -1;44031 -1;38873 -1;44227 -1;39435 -1;44293 -1;41069 -1;45252 -1;41635 -1;45400 -1;45346 -1;45551 -1;45406 -1;45623 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12741 B14976.0;22316 B14976.61;23765 B14976.62;25426 B14976.2;32837 B14976.4;28430 B14976.34;33290 B14976.36;32851 B14976.6;38794 B14976.8;28838 B14976.50;33647 B14976.52;35342 B14976.10;39415 B14976.12;38589 B14976.38;40453 B14976.40;44015 B14976.14;44276 B14976.16;32310 B14976.58;43917 B14976.60;35339 B14976.18;44031 B14976.20;38873 B14976.42;44227 B14976.44;39435 B14976.22;44293 B14976.24;41069 B14976.54;45252 B14976.56;41635 B14976.26;45400 B14976.28;45346 B14976.46;45551 B14976.48;45406 B14976.30;45623 B14976.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12735 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-621985) 33554432, degreeTerms% "12735 1;12740 -1;22773 -1;23765 -1;28418 -1;32837 -1;29023 -1;33290 -1;33299 -1;38794 -1;31437 -1;33647 -1;38859 -1;39415 -1;39222 -1;40453 -1;44208 -1;44276 -1;38146 -1;43917 -1;38595 -1;44031 -1;39252 -1;44227 -1;40457 -1;44293 -1;45169 -1;45252 -1;45340 -1;45400 -1;45454 -1;45551 -1;45560 -1;45623 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12740 B14976.0;22773 B14976.64;23765 B14976.62;28418 B14976.3;32837 B14976.4;29023 B14976.68;33290 B14976.36;33299 B14976.7;38794 B14976.8;31437 B14976.51;33647 B14976.52;38859 B14976.74;39415 B14976.12;39222 B14976.39;40453 B14976.40;44208 B14976.75;44276 B14976.16;38146 B14976.69;43917 B14976.60;38595 B14976.19;44031 B14976.20;39252 B14976.43;44227 B14976.44;40457 B14976.23;44293 B14976.24;45169 B14976.55;45252 B14976.56;45340 B14976.27;45400 B14976.28;45454 B14976.47;45551 B14976.48;45560 B14976.31;45623 B14976.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12735 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-681747) 67108864, degreeTerms% "12735 1;12739 -1;22325 -1;25426 -1;28418 -1;32837 -1;23775 -1;32851 -1;33299 -1;38794 -1;32330 -1;35342 -1;38859 -1;39415 -1;43903 -1;44015 -1;44208 -1;44276 -1;28826 -1;35339 -1;38595 -1;44031 -1;33656 -1;39435 -1;40457 -1;44293 -1;41064 -1;41635 -1;45340 -1;45400 -1;45261 -1;45406 -1;45560 -1;45623 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12739 B14976.0;22325 B14976.1;25426 B14976.2;28418 B14976.3;32837 B14976.4;23775 B14976.5;32851 B14976.6;33299 B14976.7;38794 B14976.8;32330 B14976.9;35342 B14976.10;38859 B14976.74;39415 B14976.12;43903 B14976.13;44015 B14976.14;44208 B14976.75;44276 B14976.16;28826 B14976.17;35339 B14976.18;38595 B14976.19;44031 B14976.20;33656 B14976.21;39435 B14976.22;40457 B14976.23;44293 B14976.24;41064 B14976.25;41635 B14976.26;45340 B14976.27;45400 B14976.28;45261 B14976.29;45406 B14976.30;45560 B14976.31;45623 B14976.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12735 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-981361) 67108864, degreeTerms% "12735 1;12738 -1;22808 -1;28430 -1;29023 -1;33290 -1;23775 -1;32851 -1;33299 -1;38794 -1;38180 -1;38589 -1;39222 -1;40453 -1;43903 -1;44015 -1;44208 -1;44276 -1;31467 -1;38873 -1;39252 -1;44227 -1;33656 -1;39435 -1;40457 -1;44293 -1;45162 -1;45346 -1;45454 -1;45551 -1;45261 -1;45406 -1;45560 -1;45623 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12738 B14976.0;22808 B14976.33;28430 B14976.34;29023 B14976.68;33290 B14976.36;23775 B14976.5;32851 B14976.6;33299 B14976.7;38794 B14976.8;38180 B14976.71;38589 B14976.38;39222 B14976.39;40453 B14976.40;43903 B14976.13;44015 B14976.14;44208 B14976.75;44276 B14976.16;31467 B14976.41;38873 B14976.42;39252 B14976.43;44227 B14976.44;33656 B14976.21;39435 B14976.22;40457 B14976.23;44293 B14976.24;45162 B14976.45;45346 B14976.46;45454 B14976.47;45551 B14976.48;45261 B14976.29;45406 B14976.30;45560 B14976.31;45623 B14976.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12735 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-176105) 16777216, degreeTerms% "12735 1;12737 -1;26770 -1;28838 -1;31437 -1;33647 -1;32330 -1;35342 -1;38859 -1;39415 -1;38180 -1;38589 -1;39222 -1;40453 -1;43903 -1;44015 -1;44208 -1;44276 -1;38886 -1;41069 -1;45169 -1;45252 -1;41064 -1;41635 -1;45340 -1;45400 -1;45162 -1;45346 -1;45454 -1;45551 -1;45261 -1;45406 -1;45560 -1;45623 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12737 B14976.0;26770 B14976.49;28838 B14976.50;31437 B14976.51;33647 B14976.52;32330 B14976.9;35342 B14976.10;38859 B14976.74;39415 B14976.12;38180 B14976.71;38589 B14976.38;39222 B14976.39;40453 B14976.40;43903 B14976.13;44015 B14976.14;44208 B14976.75;44276 B14976.16;38886 B14976.72;41069 B14976.54;45169 B14976.55;45252 B14976.56;41064 B14976.25;41635 B14976.26;45340 B14976.27;45400 B14976.28;45162 B14976.45;45346 B14976.46;45454 B14976.47;45551 B14976.48;45261 B14976.29;45406 B14976.30;45560 B14976.31;45623 B14976.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12735 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-135917) 16777216, degreeTerms% "12735 1;12736 -1;26728 -1;32310 -1;38146 -1;43917 -1;28826 -1;35339 -1;38595 -1;44031 -1;31467 -1;38873 -1;39252 -1;44227 -1;33656 -1;39435 -1;40457 -1;44293 -1;38886 -1;41069 -1;45169 -1;45252 -1;41064 -1;41635 -1;45340 -1;45400 -1;45162 -1;45346 -1;45454 -1;45551 -1;45261 -1;45406 -1;45560 -1;45623 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12736 B14976.0;26728 B14976.57;32310 B14976.58;38146 B14976.69;43917 B14976.60;28826 B14976.17;35339 B14976.18;38595 B14976.19;44031 B14976.20;31467 B14976.41;38873 B14976.42;39252 B14976.43;44227 B14976.44;33656 B14976.21;39435 B14976.22;40457 B14976.23;44293 B14976.24;38886 B14976.72;41069 B14976.54;45169 B14976.55;45252 B14976.56;41064 B14976.25;41635 B14976.26;45340 B14976.27;45400 B14976.28;45162 B14976.45;45346 B14976.46;45454 B14976.47;45551 B14976.48;45261 B14976.29;45406 B14976.30;45560 B14976.31;45623 B14976.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12742 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-767169) 33554432, degreeTerms% "12742 1;12745 -1;22319 -1;23769 -1;25427 -1;32841 -2;28421 -1;33292 -1;38795 -1;28829 -1;33649 -1;35341 -2;39420 -2;38590 -1;40454 -1;44019 -2;44280 -2;32315 -1;43906 -1;38864 -1;44214 -1;41066 -1;45255 -1;41636 -1;45402 -2;45342 -1;45554 -1;45624 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12745 B14976.73;22319 B14976.61;23769 B14976.62;25427 B14976.2;32841 B14976.4;28421 B14976.34;33292 B14976.36;32841 B14976.6;38795 B14976.8;28829 B14976.50;33649 B14976.52;35341 B14976.10;39420 B14976.12;38590 B14976.38;40454 B14976.40;44019 B14976.14;44280 B14976.16;32315 B14976.58;43906 B14976.60;35341 B14976.18;44019 B14976.20;38864 B14976.42;44214 B14976.44;39420 B14976.22;44280 B14976.24;41066 B14976.54;45255 B14976.56;41636 B14976.63;45402 B14976.28;45342 B14976.46;45554 B14976.48;45402 B14976.30;45624 B14976.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12742 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1382809) 67108864, degreeTerms% "12742 1;12744 -1;22780 -1;23769 -1;28421 -1;32841 -1;29025 -1;33292 -2;38795 -1;31442 -1;33649 -1;38864 -1;39420 -1;39226 -2;40454 -2;44214 -2;44280 -2;38156 -1;43906 -1;38590 -1;44019 -1;45165 -1;45255 -1;45342 -1;45402 -1;45455 -1;45554 -2;45624 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12744 B14976.73;22780 B14976.64;23769 B14976.62;28421 B14976.3;32841 B14976.4;29025 B14976.68;33292 B14976.36;33292 B14976.7;38795 B14976.8;31442 B14976.51;33649 B14976.52;38864 B14976.74;39420 B14976.12;39226 B14976.39;40454 B14976.40;44214 B14976.75;44280 B14976.16;38156 B14976.69;43906 B14976.60;38590 B14976.19;44019 B14976.20;39226 B14976.43;44214 B14976.44;40454 B14976.23;44280 B14976.24;45165 B14976.70;45255 B14976.56;45342 B14976.27;45402 B14976.28;45455 B14976.47;45554 B14976.48;45554 B14976.31;45624 B14976.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12742 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-767169) 33554432, degreeTerms% "12742 1;12745 -1;22319 -1;25427 -1;28421 -1;32841 -2;23769 -1;33292 -1;38795 -1;32315 -1;35341 -2;38864 -1;39420 -2;43906 -1;44019 -2;44214 -1;44280 -2;28829 -1;38590 -1;33649 -1;40454 -1;41066 -1;41636 -1;45342 -1;45402 -2;45255 -1;45554 -1;45624 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12745 B14976.73;22319 B14976.61;23769 B14976.62;25427 B14976.2;32841 B14976.4;28421 B14976.34;33292 B14976.36;32841 B14976.6;38795 B14976.8;28829 B14976.50;33649 B14976.52;35341 B14976.10;39420 B14976.12;38590 B14976.38;40454 B14976.40;44019 B14976.14;44280 B14976.16;32315 B14976.58;43906 B14976.60;35341 B14976.18;44019 B14976.20;38864 B14976.42;44214 B14976.44;39420 B14976.22;44280 B14976.24;41066 B14976.54;45255 B14976.56;41636 B14976.63;45402 B14976.28;45342 B14976.46;45554 B14976.48;45402 B14976.30;45624 B14976.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12742 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1382809) 67108864, degreeTerms% "12742 1;12744 -1;22780 -1;28421 -1;29025 -1;33292 -2;23769 -1;32841 -1;38795 -1;38156 -1;38590 -1;39226 -2;40454 -2;43906 -1;44019 -1;44214 -2;44280 -2;31442 -1;38864 -1;33649 -1;39420 -1;45165 -1;45342 -1;45455 -1;45554 -2;45255 -1;45402 -1;45624 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12744 B14976.73;22780 B14976.64;23769 B14976.62;28421 B14976.3;32841 B14976.4;29025 B14976.68;33292 B14976.36;33292 B14976.7;38795 B14976.8;31442 B14976.51;33649 B14976.52;38864 B14976.74;39420 B14976.12;39226 B14976.39;40454 B14976.40;44214 B14976.75;44280 B14976.16;38156 B14976.69;43906 B14976.60;38590 B14976.19;44019 B14976.20;39226 B14976.43;44214 B14976.44;40454 B14976.23;44280 B14976.24;45165 B14976.70;45255 B14976.56;45342 B14976.27;45402 B14976.28;45455 B14976.47;45554 B14976.48;45554 B14976.31;45624 B14976.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12742 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-624227) 33554432, degreeTerms% "12742 1;12743 -1;26735 -1;28829 -1;31442 -1;33649 -1;32315 -1;35341 -1;38864 -1;39420 -1;38156 -1;38590 -1;39226 -1;40454 -1;43906 -1;44019 -1;44214 -1;44280 -1;38888 -1;41066 -2;45165 -2;45255 -2;41636 -1;45342 -2;45402 -2;45455 -1;45554 -2;45624 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12743 B14976.73;26735 B14976.49;28829 B14976.50;31442 B14976.51;33649 B14976.52;32315 B14976.9;35341 B14976.10;38864 B14976.74;39420 B14976.12;38156 B14976.37;38590 B14976.38;39226 B14976.39;40454 B14976.40;43906 B14976.13;44019 B14976.14;44214 B14976.75;44280 B14976.16;38888 B14976.53;41066 B14976.54;45165 B14976.70;45255 B14976.56;41066 B14976.25;41636 B14976.63;45342 B14976.27;45402 B14976.28;45165 B14976.45;45342 B14976.46;45455 B14976.47;45554 B14976.48;45255 B14976.29;45402 B14976.30;45554 B14976.31;45624 B14976.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5943, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12742 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-624227) 33554432, degreeTerms% "12742 1;12743 -1;26735 -1;32315 -1;38156 -1;43906 -1;28829 -1;35341 -1;38590 -1;44019 -1;31442 -1;38864 -1;39226 -1;44214 -1;33649 -1;39420 -1;40454 -1;44280 -1;38888 -1;41066 -2;45165 -2;45255 -2;41636 -1;45342 -2;45402 -2;45455 -1;45554 -2;45624 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12743 B14976.73;26735 B14976.49;28829 B14976.50;31442 B14976.51;33649 B14976.52;32315 B14976.9;35341 B14976.10;38864 B14976.74;39420 B14976.12;38156 B14976.37;38590 B14976.38;39226 B14976.39;40454 B14976.40;43906 B14976.13;44019 B14976.14;44214 B14976.75;44280 B14976.16;38888 B14976.53;41066 B14976.54;45165 B14976.70;45255 B14976.56;41066 B14976.25;41636 B14976.63;45342 B14976.27;45402 B14976.28;45165 B14976.45;45342 B14976.46;45455 B14976.47;45554 B14976.48;45255 B14976.29;45402 B14976.30;45554 B14976.31;45624 B14976.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05943.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12746 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-80921) 4194304, degreeTerms% "12746 1;12752 -1;22326 -1;23776 -1;25428 -1;32852 -1;28478 -1;33374 -1;35194 -1;39436 -1;28488 -1;33385 -1;35208 -1;39459 -1;38353 -1;39916 -1;44033 -1;44349 -1;31331 -1;44804 -1;32893 -1;44893 -1;38902 -1;45128 -1;39499 -1;45296 -1;38909 -1;45140 -1;39508 -1;45329 -1;44311 -1;45662 -1;44396 -1;45713 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12752 B14976.76;22326 B14976.77;23776 B14976.78;25428 B14976.79;32852 B14976.80;28478 B14976.81;33374 B14976.82;35194 B14976.83;39436 B14976.84;28488 B14976.85;33385 B14976.86;35208 B14976.87;39459 B14976.88;38353 B14976.89;39916 B14976.90;44033 B14976.91;44349 B14976.92;31331 B14976.93;44804 B14976.94;32893 B14976.95;44893 B14976.96;38902 B14976.97;45128 B14976.98;39499 B14976.99;45296 B14976.100;38909 B14976.101;45140 B14976.102;39508 B14976.103;45329 B14976.104;44311 B14976.105;45662 B14976.106;44396 B14976.107;45713 B14976.108"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12746 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-798565) 67108864, degreeTerms% "12746 1;12751 -1;22903 -1;23776 -1;31342 -1;32852 -1;29109 -1;33374 -1;38875 -1;39436 -1;29131 -1;33385 -1;38886 -1;39459 -1;35898 -1;39916 -1;44294 -1;44349 -1;38252 -1;44804 -1;44813 -1;44893 -1;40961 -1;45128 -1;45150 -1;45296 -1;40990 -1;45140 -1;45162 -1;45329 -1;42071 -1;45662 -1;45682 -1;45713 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12751 B14976.76;22903 B14976.109;23776 B14976.78;31342 B14976.110;32852 B14976.80;29109 B14976.111;33374 B14976.82;38875 B14976.112;39436 B14976.84;29131 B14976.113;33385 B14976.86;38886 B14976.114;39459 B14976.88;35898 B14976.115;39916 B14976.90;44294 B14976.116;44349 B14976.92;38252 B14976.117;44804 B14976.94;44813 B14976.118;44893 B14976.96;40961 B14976.119;45128 B14976.98;45150 B14976.120;45296 B14976.100;40990 B14976.121;45140 B14976.102;45162 B14976.122;45329 B14976.104;42071 B14976.123;45662 B14976.106;45682 B14976.124;45713 B14976.108"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15008
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15024

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12746 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1094953) 67108864, degreeTerms% "12746 1;12750 -1;22353 -1;25428 -1;31342 -1;32852 -1;28512 -1;35194 -1;38875 -1;39436 -1;28532 -1;35208 -1;38886 -1;39459 -1;38389 -1;44033 -1;44294 -1;44349 -1;23799 -1;32893 -1;44813 -1;44893 -1;33430 -1;39499 -1;45150 -1;45296 -1;33439 -1;39508 -1;45162 -1;45329 -1;39941 -1;44396 -1;45682 -1;45713 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12750 B14976.76;22353 B14976.125;25428 B14976.79;31342 B14976.110;32852 B14976.80;28512 B14976.126;35194 B14976.83;38875 B14976.112;39436 B14976.84;28532 B14976.127;35208 B14976.87;38886 B14976.114;39459 B14976.88;38389 B14976.128;44033 B14976.91;44294 B14976.116;44349 B14976.92;23799 B14976.129;32893 B14976.95;44813 B14976.118;44893 B14976.96;33430 B14976.130;39499 B14976.99;45150 B14976.120;45296 B14976.100;33439 B14976.131;39508 B14976.103;45162 B14976.122;45329 B14976.104;39941 B14976.132;44396 B14976.107;45682 B14976.124;45713 B14976.108"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12746 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1564809) 67108864, degreeTerms% "12746 1;12749 -1;25668 -1;28478 -1;29109 -1;33374 -1;28512 -1;35194 -1;38875 -1;39436 -1;29682 -1;38353 -1;35898 -1;39916 -1;38389 -1;44033 -1;44294 -1;44349 -1;29122 -1;38902 -1;40961 -1;45128 -1;33430 -1;39499 -1;45150 -1;45296 -1;35903 -1;44311 -1;42071 -1;45662 -1;39941 -1;44396 -1;45682 -1;45713 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12749 B14976.76;25668 B14976.133;28478 B14976.81;29109 B14976.111;33374 B14976.82;28512 B14976.126;35194 B14976.83;38875 B14976.112;39436 B14976.84;29682 B14976.134;38353 B14976.89;35898 B14976.115;39916 B14976.90;38389 B14976.128;44033 B14976.91;44294 B14976.116;44349 B14976.92;29122 B14976.135;38902 B14976.97;40961 B14976.119;45128 B14976.98;33430 B14976.130;39499 B14976.99;45150 B14976.120;45296 B14976.100;35903 B14976.136;44311 B14976.105;42071 B14976.123;45662 B14976.106;39941 B14976.132;44396 B14976.107;45682 B14976.124;45713 B14976.108"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12746 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-710649) 16777216, degreeTerms% "12746 1;12748 -1;25686 -1;28488 -1;29131 -1;33385 -1;28532 -1;35208 -1;38886 -1;39459 -1;29682 -1;38353 -1;35898 -1;39916 -1;38389 -1;44033 -1;44294 -1;44349 -1;29136 -1;38909 -1;40990 -1;45140 -1;33439 -1;39508 -1;45162 -1;45329 -1;35903 -1;44311 -1;42071 -1;45662 -1;39941 -1;44396 -1;45682 -1;45713 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12748 B14976.76;25686 B14976.137;28488 B14976.85;29131 B14976.113;33385 B14976.86;28532 B14976.127;35208 B14976.87;38886 B14976.114;39459 B14976.88;29682 B14976.134;38353 B14976.89;35898 B14976.115;39916 B14976.90;38389 B14976.128;44033 B14976.91;44294 B14976.116;44349 B14976.92;29136 B14976.138;38909 B14976.101;40990 B14976.121;45140 B14976.102;33439 B14976.131;39508 B14976.103;45162 B14976.122;45329 B14976.104;35903 B14976.136;44311 B14976.105;42071 B14976.123;45662 B14976.106;39941 B14976.132;44396 B14976.107;45682 B14976.124;45713 B14976.108"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12746 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2836163) 67108864, degreeTerms% "12746 1;12747 -1;22914 -1;31331 -1;38252 -1;44804 -1;23799 -1;32893 -1;44813 -1;44893 -1;29122 -1;38902 -1;40961 -1;45128 -1;33430 -1;39499 -1;45150 -1;45296 -1;29136 -1;38909 -1;40990 -1;45140 -1;33439 -1;39508 -1;45162 -1;45329 -1;35903 -1;44311 -1;42071 -1;45662 -1;39941 -1;44396 -1;45682 -1;45713 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12747 B14976.76;22914 B14976.139;31331 B14976.93;38252 B14976.117;44804 B14976.94;23799 B14976.129;32893 B14976.95;44813 B14976.118;44893 B14976.96;29122 B14976.135;38902 B14976.97;40961 B14976.119;45128 B14976.98;33430 B14976.130;39499 B14976.99;45150 B14976.120;45296 B14976.100;29136 B14976.138;38909 B14976.101;40990 B14976.121;45140 B14976.102;33439 B14976.131;39508 B14976.103;45162 B14976.122;45329 B14976.104;35903 B14976.136;44311 B14976.105;42071 B14976.123;45662 B14976.106;39941 B14976.132;44396 B14976.107;45682 B14976.124;45713 B14976.108"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12753 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1769735) 33554432, degreeTerms% "12753 1;12758 -1;22327 -1;23777 -1;25429 -1;32853 -1;28479 -2;33375 -2;35196 -2;39438 -2;38354 -1;39917 -1;44034 -1;44350 -1;31332 -1;44806 -1;32894 -1;44896 -1;38904 -2;45131 -2;39501 -2;45299 -2;44312 -1;45663 -1;44397 -1;45714 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12758 B14976.76;22327 B14976.77;23777 B14976.78;25429 B14976.79;32853 B14976.80;28479 B14976.81;33375 B14976.82;35196 B14976.83;39438 B14976.84;28479 B14976.85;33375 B14976.86;35196 B14976.87;39438 B14976.88;38354 B14976.89;39917 B14976.90;44034 B14976.91;44350 B14976.92;31332 B14976.93;44806 B14976.94;32894 B14976.95;44896 B14976.96;38904 B14976.97;45131 B14976.98;39501 B14976.99;45299 B14976.100;38904 B14976.101;45131 B14976.140;39501 B14976.103;45299 B14976.104;44312 B14976.105;45663 B14976.106;44397 B14976.107;45714 B14976.108"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12753 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2993249) 33554432, degreeTerms% "12753 1;12757 -1;22904 -1;23777 -1;31343 -1;32853 -1;29113 -2;33375 -2;38876 -2;39438 -2;35900 -1;39917 -1;44295 -1;44350 -1;38254 -1;44806 -1;44815 -1;44896 -1;40969 -2;45131 -2;45152 -2;45299 -2;42073 -1;45663 -1;45683 -1;45714 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12757 B14976.76;22904 B14976.109;23777 B14976.78;31343 B14976.110;32853 B14976.80;29113 B14976.111;33375 B14976.82;38876 B14976.112;39438 B14976.84;29113 B14976.113;33375 B14976.86;38876 B14976.114;39438 B14976.88;35900 B14976.115;39917 B14976.90;44295 B14976.116;44350 B14976.92;38254 B14976.117;44806 B14976.94;44815 B14976.118;44896 B14976.96;40969 B14976.119;45131 B14976.98;45152 B14976.120;45299 B14976.100;40969 B14976.121;45131 B14976.140;45152 B14976.122;45299 B14976.104;42073 B14976.123;45663 B14976.106;45683 B14976.124;45714 B14976.108"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12753 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1396569) 8388608, degreeTerms% "12753 1;12756 -1;22354 -1;25429 -1;31343 -1;32853 -1;28517 -2;35196 -2;38876 -2;39438 -2;38391 -1;44034 -1;44295 -1;44350 -1;23800 -1;32894 -1;44815 -1;44896 -1;33433 -2;39501 -2;45152 -2;45299 -2;39942 -1;44397 -1;45683 -1;45714 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12756 B14976.76;22354 B14976.125;25429 B14976.79;31343 B14976.110;32853 B14976.80;28517 B14976.126;35196 B14976.83;38876 B14976.112;39438 B14976.84;28517 B14976.127;35196 B14976.87;38876 B14976.114;39438 B14976.88;38391 B14976.128;44034 B14976.91;44295 B14976.116;44350 B14976.92;23800 B14976.129;32894 B14976.95;44815 B14976.118;44896 B14976.96;33433 B14976.130;39501 B14976.99;45152 B14976.120;45299 B14976.100;33433 B14976.131;39501 B14976.103;45152 B14976.122;45299 B14976.104;39942 B14976.132;44397 B14976.107;45683 B14976.124;45714 B14976.108"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12753 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2225959) 33554432, degreeTerms% "12753 1;12755 -1;25672 -1;28479 -1;29113 -1;33375 -1;28517 -1;35196 -1;38876 -1;39438 -1;29685 -1;38354 -1;35900 -1;39917 -1;38391 -1;44034 -1;44295 -1;44350 -1;29126 -1;38904 -1;40969 -1;45131 -1;33433 -1;39501 -1;45152 -1;45299 -1;35905 -1;44312 -1;42073 -1;45663 -1;39942 -1;44397 -1;45683 -1;45714 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12755 B14976.141;25672 B14976.133;28479 B14976.81;29113 B14976.111;33375 B14976.82;28517 B14976.126;35196 B14976.83;38876 B14976.112;39438 B14976.84;29685 B14976.134;38354 B14976.89;35900 B14976.115;39917 B14976.90;38391 B14976.128;44034 B14976.91;44295 B14976.116;44350 B14976.92;29126 B14976.135;38904 B14976.97;40969 B14976.119;45131 B14976.98;33433 B14976.130;39501 B14976.99;45152 B14976.120;45299 B14976.100;35905 B14976.136;44312 B14976.105;42073 B14976.123;45663 B14976.106;39942 B14976.132;44397 B14976.107;45683 B14976.124;45714 B14976.108"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-2225959) 33554432, degreeTerms% "12753 1;12755 -1;25672 -1;28479 -1;29113 -1;33375 -1;28517 -1;35196 -1;38876 -1;39438 -1;29685 -1;38354 -1;35900 -1;39917 -1;38391 -1;44034 -1;44295 -1;44350 -1;29126 -1;38904 -1;40969 -1;45131 -1;33433 -1;39501 -1;45152 -1;45299 -1;35905 -1;44312 -1;42073 -1;45663 -1;39942 -1;44397 -1;45683 -1;45714 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12753 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-6638961) 67108864, degreeTerms% "12753 1;12754 -1;22915 -1;31332 -1;38254 -1;44806 -1;23800 -1;32894 -1;44815 -1;44896 -1;29126 -2;38904 -2;40969 -2;45131 -2;33433 -2;39501 -2;45152 -2;45299 -2;35905 -1;44312 -1;42073 -1;45663 -1;39942 -1;44397 -1;45683 -1;45714 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12754 B14976.76;22915 B14976.139;31332 B14976.93;38254 B14976.117;44806 B14976.94;23800 B14976.129;32894 B14976.95;44815 B14976.118;44896 B14976.96;29126 B14976.135;38904 B14976.97;40969 B14976.119;45131 B14976.98;33433 B14976.130;39501 B14976.99;45152 B14976.120;45299 B14976.100;29126 B14976.138;38904 B14976.101;40969 B14976.121;45131 B14976.140;33433 B14976.131;39501 B14976.103;45152 B14976.122;45299 B14976.104;35905 B14976.136;44312 B14976.105;42073 B14976.123;45663 B14976.106;39942 B14976.132;44397 B14976.107;45683 B14976.124;45714 B14976.108"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12759 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-287491) 16777216, degreeTerms% "12759 1;12765 -1;22328 -1;23778 -1;25430 -1;32855 -1;28480 -1;33377 -1;35195 -1;39439 -1;28489 -1;33387 -1;35203 -1;39460 -1;38356 -1;39919 -1;44035 -1;44351 -1;31313 -1;44805 -1;32881 -1;44895 -1;38881 -1;45130 -1;39481 -1;45298 -1;38884 -1;45141 -1;39483 -1;45321 -1;44300 -1;45664 -1;44380 -1;45715 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12765 B14976.76;22328 B14976.77;23778 B14976.78;25430 B14976.79;32855 B14976.80;28480 B14976.81;33377 B14976.82;35195 B14976.83;39439 B14976.84;28489 B14976.85;33387 B14976.86;35203 B14976.87;39460 B14976.88;38356 B14976.89;39919 B14976.90;44035 B14976.91;44351 B14976.92;31313 B14976.93;44805 B14976.142;32881 B14976.95;44895 B14976.96;38881 B14976.143;45130 B14976.98;39481 B14976.99;45298 B14976.100;38884 B14976.144;45141 B14976.102;39483 B14976.103;45321 B14976.104;44300 B14976.145;45664 B14976.106;44380 B14976.107;45715 B14976.108"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12759 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-5599861) 67108864, degreeTerms% "12759 1;12764 -1;22905 -1;23778 -1;31344 -1;32855 -1;29114 -1;33377 -1;38877 -1;39439 -1;29132 -1;33387 -1;38887 -1;39460 -1;35902 -1;39919 -1;44296 -1;44351 -1;38244 -1;44805 -1;44814 -1;44895 -1;40967 -1;45130 -1;45151 -1;45298 -1;40985 -1;45141 -1;45159 -1;45321 -1;42079 -1;45664 -1;45677 -1;45715 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12764 B14976.76;22905 B14976.109;23778 B14976.78;31344 B14976.110;32855 B14976.80;29114 B14976.111;33377 B14976.82;38877 B14976.112;39439 B14976.84;29132 B14976.113;33387 B14976.86;38887 B14976.114;39460 B14976.88;35902 B14976.115;39919 B14976.90;44296 B14976.116;44351 B14976.92;38244 B14976.146;44805 B14976.142;44814 B14976.118;44895 B14976.96;40967 B14976.119;45130 B14976.98;45151 B14976.120;45298 B14976.100;40985 B14976.147;45141 B14976.102;45159 B14976.122;45321 B14976.104;42079 B14976.123;45664 B14976.106;45677 B14976.124;45715 B14976.108"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12759 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-4091881) 67108864, degreeTerms% "12759 1;12763 -1;22348 -1;25430 -1;31344 -1;32855 -1;28515 -1;35195 -1;38877 -1;39439 -1;28529 -1;35203 -1;38887 -1;39460 -1;38380 -1;44035 -1;44296 -1;44351 -1;23793 -1;32881 -1;44814 -1;44895 -1;33415 -1;39481 -1;45151 -1;45298 -1;33418 -1;39483 -1;45159 -1;45321 -1;39908 -1;44380 -1;45677 -1;45715 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12763 B14976.76;22348 B14976.125;25430 B14976.79;31344 B14976.110;32855 B14976.80;28515 B14976.126;35195 B14976.83;38877 B14976.112;39439 B14976.84;28529 B14976.127;35203 B14976.87;38887 B14976.114;39460 B14976.88;38380 B14976.128;44035 B14976.91;44296 B14976.116;44351 B14976.92;23793 B14976.129;32881 B14976.95;44814 B14976.118;44895 B14976.96;33415 B14976.130;39481 B14976.99;45151 B14976.120;45298 B14976.100;33418 B14976.131;39483 B14976.103;45159 B14976.122;45321 B14976.104;39908 B14976.132;44380 B14976.107;45677 B14976.124;45715 B14976.108"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12759 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3930569) 67108864, degreeTerms% "12759 1;12762 -1;25673 -1;28480 -1;29114 -1;33377 -1;28515 -1;35195 -1;38877 -1;39439 -1;29690 -1;38356 -1;35902 -1;39919 -1;38380 -1;44035 -1;44296 -1;44351 -1;29087 -1;38881 -1;40967 -1;45130 -1;33415 -1;39481 -1;45151 -1;45298 -1;35891 -1;44300 -1;42079 -1;45664 -1;39908 -1;44380 -1;45677 -1;45715 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12762 B14976.76;25673 B14976.133;28480 B14976.81;29114 B14976.111;33377 B14976.82;28515 B14976.126;35195 B14976.83;38877 B14976.112;39439 B14976.84;29690 B14976.134;38356 B14976.89;35902 B14976.115;39919 B14976.90;38380 B14976.128;44035 B14976.91;44296 B14976.116;44351 B14976.92;29087 B14976.135;38881 B14976.143;40967 B14976.119;45130 B14976.98;33415 B14976.130;39481 B14976.99;45151 B14976.120;45298 B14976.100;35891 B14976.136;44300 B14976.145;42079 B14976.123;45664 B14976.106;39908 B14976.132;44380 B14976.107;45677 B14976.124;45715 B14976.108"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12759 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-4415399) 67108864, degreeTerms% "12759 1;12761 -1;25687 -1;28489 -1;29132 -1;33387 -1;28529 -1;35203 -1;38887 -1;39460 -1;29690 -1;38356 -1;35902 -1;39919 -1;38380 -1;44035 -1;44296 -1;44351 -1;29091 -1;38884 -1;40985 -1;45141 -1;33418 -1;39483 -1;45159 -1;45321 -1;35891 -1;44300 -1;42079 -1;45664 -1;39908 -1;44380 -1;45677 -1;45715 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12761 B14976.76;25687 B14976.137;28489 B14976.85;29132 B14976.113;33387 B14976.86;28529 B14976.127;35203 B14976.87;38887 B14976.114;39460 B14976.88;29690 B14976.134;38356 B14976.89;35902 B14976.115;39919 B14976.90;38380 B14976.128;44035 B14976.91;44296 B14976.116;44351 B14976.92;29091 B14976.138;38884 B14976.144;40985 B14976.147;45141 B14976.102;33418 B14976.131;39483 B14976.103;45159 B14976.122;45321 B14976.104;35891 B14976.136;44300 B14976.145;42079 B14976.123;45664 B14976.106;39908 B14976.132;44380 B14976.107;45677 B14976.124;45715 B14976.108"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5948, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12759 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1407253) 33554432, degreeTerms% "12759 1;12760 -1;22891 -1;31313 -1;38244 -1;44805 -1;23793 -1;32881 -1;44814 -1;44895 -1;29087 -1;38881 -1;40967 -1;45130 -1;33415 -1;39481 -1;45151 -1;45298 -1;29091 -1;38884 -1;40985 -1;45141 -1;33418 -1;39483 -1;45159 -1;45321 -1;35891 -1;44300 -1;42079 -1;45664 -1;39908 -1;44380 -1;45677 -1;45715 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12760 B14976.76;22891 B14976.139;31313 B14976.93;38244 B14976.146;44805 B14976.142;23793 B14976.129;32881 B14976.95;44814 B14976.118;44895 B14976.96;29087 B14976.135;38881 B14976.143;40967 B14976.119;45130 B14976.98;33415 B14976.130;39481 B14976.99;45151 B14976.120;45298 B14976.100;29091 B14976.138;38884 B14976.144;40985 B14976.147;45141 B14976.102;33418 B14976.131;39483 B14976.103;45159 B14976.122;45321 B14976.104;35891 B14976.136;44300 B14976.145;42079 B14976.123;45664 B14976.106;39908 B14976.132;44380 B14976.107;45677 B14976.124;45715 B14976.108"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05948.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15024
end
