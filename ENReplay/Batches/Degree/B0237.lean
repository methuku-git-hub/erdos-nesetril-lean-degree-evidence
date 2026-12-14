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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows15168
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P024
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P061
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072
public import ENReplay.Keys.P073
public import ENReplay.Keys.P074

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows15168

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12887 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-694157) 67108864, degreeTerms% "12887 1;12891 -1;24355 -1;25491 -1;31367 -1;32913 -1;32684 -1;35345 -1;38920 -1;39530 -1;32703 -1;35361 -1;38930 -1;39551 -1;43932 -1;44059 -1;44321 -1;44423 -1;32881 -1;35499 -1;44895 -1;44968 -1;41229 -1;41638 -1;45409 -1;45485 -1;41238 -1;41653 -1;45421 -1;45496 -1;45801 -1;45862 -1;45934 -1;46018 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12891 B15168.0;24355 B15168.1;25491 B15168.2;31367 B15168.3;32913 B15168.4;32684 B15168.5;35345 B15168.6;38920 B15168.7;39530 B15168.8;32703 B15168.9;35361 B15168.10;38930 B15168.11;39551 B15168.12;43932 B15168.13;44059 B15168.14;44321 B15168.15;44423 B15168.16;32881 B15168.17;35499 B15168.18;44895 B15168.19;44968 B15168.20;41229 B15168.21;41638 B15168.22;45409 B15168.23;45485 B15168.24;41238 B15168.25;41653 B15168.26;45421 B15168.27;45496 B15168.28;45801 B15168.29;45862 B15168.30;45934 B15168.31;46018 B15168.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12887 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1072217) 67108864, degreeTerms% "12887 1;12890 -1;25871 -1;28591 -1;29246 -1;33455 -1;32684 -1;35345 -1;38920 -1;39530 -1;33136 -1;38407 -1;36026 -1;39980 -1;43932 -1;44059 -1;44321 -1;44423 -1;37254 -1;40993 -1;41564 -1;45198 -1;41229 -1;41638 -1;45409 -1;45485 -1;42069 -1;45646 -1;42946 -1;45748 -1;45801 -1;45862 -1;45934 -1;46018 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12890 B15168.0;25871 B15168.33;28591 B15168.34;29246 B15168.35;33455 B15168.36;32684 B15168.5;35345 B15168.6;38920 B15168.7;39530 B15168.8;33136 B15168.37;38407 B15168.38;36026 B15168.39;39980 B15168.40;43932 B15168.13;44059 B15168.14;44321 B15168.15;44423 B15168.16;37254 B15168.41;40993 B15168.42;41564 B15168.43;45198 B15168.44;41229 B15168.21;41638 B15168.22;45409 B15168.23;45485 B15168.24;42069 B15168.45;45646 B15168.46;42946 B15168.47;45748 B15168.48;45801 B15168.29;45862 B15168.30;45934 B15168.31;46018 B15168.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12887 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (616651) 33554432, degreeTerms% "12887 1;12889 -1;25906 -1;28610 -1;29264 -1;33465 -1;32703 -1;35361 -1;38930 -1;39551 -1;33136 -1;38407 -1;36026 -1;39980 -1;43932 -1;44059 -1;44321 -1;44423 -1;37292 -1;41007 -1;41584 -1;45208 -1;41238 -1;41653 -1;45421 -1;45496 -1;42069 -1;45646 -1;42946 -1;45748 -1;45801 -1;45862 -1;45934 -1;46018 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12889 B15168.0;25906 B15168.49;28610 B15168.50;29264 B15168.51;33465 B15168.52;32703 B15168.9;35361 B15168.10;38930 B15168.11;39551 B15168.12;33136 B15168.37;38407 B15168.38;36026 B15168.39;39980 B15168.40;43932 B15168.13;44059 B15168.14;44321 B15168.15;44423 B15168.16;37292 B15168.53;41007 B15168.54;41584 B15168.55;45208 B15168.56;41238 B15168.25;41653 B15168.26;45421 B15168.27;45496 B15168.28;42069 B15168.45;45646 B15168.46;42946 B15168.47;45748 B15168.48;45801 B15168.29;45862 B15168.30;45934 B15168.31;46018 B15168.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12887 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (615925) 33554432, degreeTerms% "12887 1;12888 -1;30420 -1;32371 -1;38479 -1;44832 -1;32881 -1;35499 -1;44895 -1;44968 -1;37254 -1;40993 -1;41564 -1;45198 -1;41229 -1;41638 -1;45409 -1;45485 -1;37292 -1;41007 -1;41584 -1;45208 -1;41238 -1;41653 -1;45421 -1;45496 -1;42069 -1;45646 -1;42946 -1;45748 -1;45801 -1;45862 -1;45934 -1;46018 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12888 B15168.0;30420 B15168.57;32371 B15168.58;38479 B15168.59;44832 B15168.60;32881 B15168.17;35499 B15168.18;44895 B15168.19;44968 B15168.20;37254 B15168.41;40993 B15168.42;41564 B15168.43;45198 B15168.44;41229 B15168.21;41638 B15168.22;45409 B15168.23;45485 B15168.24;37292 B15168.53;41007 B15168.54;41584 B15168.55;45208 B15168.56;41238 B15168.25;41653 B15168.26;45421 B15168.27;45496 B15168.28;42069 B15168.45;45646 B15168.46;42946 B15168.47;45748 B15168.48;45801 B15168.29;45862 B15168.30;45934 B15168.31;46018 B15168.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12894 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-70285) 4194304, degreeTerms% "12894 1;12900 -1;22369 -1;23813 -1;25493 -1;32914 -1;28596 -1;33456 -1;35348 -1;39531 -1;28615 -1;33466 -1;35370 -1;39552 -1;38408 -1;39964 -1;44060 -1;44425 -1;32387 -1;44843 -1;35510 -1;44971 -1;41000 -1;45200 -1;41644 -1;45490 -1;41038 -1;45210 -1;41686 -1;45501 -1;45650 -1;45752 -1;45863 -1;46019 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12900 B15168.0;22369 B15168.61;23813 B15168.62;25493 B15168.2;32914 B15168.4;28596 B15168.34;33456 B15168.36;35348 B15168.6;39531 B15168.8;28615 B15168.50;33466 B15168.52;35370 B15168.10;39552 B15168.12;38408 B15168.38;39964 B15168.40;44060 B15168.14;44425 B15168.16;32387 B15168.58;44843 B15168.60;35510 B15168.18;44971 B15168.20;41000 B15168.42;45200 B15168.44;41644 B15168.22;45490 B15168.24;41038 B15168.54;45210 B15168.56;41686 B15168.26;45501 B15168.28;45650 B15168.46;45752 B15168.48;45863 B15168.30;46019 B15168.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12894 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1369129) 67108864, degreeTerms% "12894 1;12899 -1;22927 -1;23813 -1;31355 -1;32914 -1;29217 -1;33456 -1;38921 -1;39531 -1;29221 -1;33466 -1;38922 -1;39552 -1;36014 -1;39964 -1;44322 -1;44425 -1;38468 -1;44843 -1;44898 -1;44971 -1;41562 -1;45200 -1;45413 -1;45490 -1;41578 -1;45210 -1;45426 -1;45501 -1;42933 -1;45752 -1;45935 -1;46019 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12899 B15168.0;22927 B15168.63;23813 B15168.62;31355 B15168.64;32914 B15168.4;29217 B15168.35;33456 B15168.36;38921 B15168.7;39531 B15168.8;29221 B15168.51;33466 B15168.52;38922 B15168.65;39552 B15168.12;36014 B15168.39;39964 B15168.40;44322 B15168.15;44425 B15168.16;38468 B15168.59;44843 B15168.60;44898 B15168.19;44971 B15168.20;41562 B15168.43;45200 B15168.44;45413 B15168.23;45490 B15168.24;41578 B15168.55;45210 B15168.56;45426 B15168.66;45501 B15168.28;42933 B15168.47;45752 B15168.48;45935 B15168.31;46019 B15168.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12894 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1522339) 67108864, degreeTerms% "12894 1;12898 -1;24329 -1;25493 -1;31355 -1;32914 -1;32656 -1;35348 -1;38921 -1;39531 -1;32661 -1;35370 -1;38922 -1;39552 -1;43933 -1;44060 -1;44322 -1;44425 -1;32868 -1;35510 -1;44898 -1;44971 -1;41211 -1;41644 -1;45413 -1;45490 -1;41214 -1;41686 -1;45426 -1;45501 -1;45795 -1;45863 -1;45935 -1;46019 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12898 B15168.0;24329 B15168.1;25493 B15168.2;31355 B15168.64;32914 B15168.4;32656 B15168.5;35348 B15168.6;38921 B15168.7;39531 B15168.8;32661 B15168.9;35370 B15168.10;38922 B15168.65;39552 B15168.12;43933 B15168.13;44060 B15168.14;44322 B15168.15;44425 B15168.16;32868 B15168.17;35510 B15168.18;44898 B15168.19;44971 B15168.20;41211 B15168.21;41644 B15168.22;45413 B15168.23;45490 B15168.24;41214 B15168.25;41686 B15168.26;45426 B15168.66;45501 B15168.28;45795 B15168.29;45863 B15168.30;45935 B15168.31;46019 B15168.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12894 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1291319) 67108864, degreeTerms% "12894 1;12897 -1;25872 -1;28596 -1;29217 -1;33456 -1;32656 -1;35348 -1;38921 -1;39531 -1;33135 -1;38408 -1;36014 -1;39964 -1;43933 -1;44060 -1;44322 -1;44425 -1;37259 -1;41000 -1;41562 -1;45200 -1;41211 -1;41644 -1;45413 -1;45490 -1;42070 -1;45650 -1;42933 -1;45752 -1;45795 -1;45863 -1;45935 -1;46019 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12897 B15168.0;25872 B15168.33;28596 B15168.34;29217 B15168.35;33456 B15168.36;32656 B15168.5;35348 B15168.6;38921 B15168.7;39531 B15168.8;33135 B15168.37;38408 B15168.38;36014 B15168.39;39964 B15168.40;43933 B15168.13;44060 B15168.14;44322 B15168.15;44425 B15168.16;37259 B15168.41;41000 B15168.42;41562 B15168.43;45200 B15168.44;41211 B15168.21;41644 B15168.22;45413 B15168.23;45490 B15168.24;42070 B15168.67;45650 B15168.46;42933 B15168.47;45752 B15168.48;45795 B15168.29;45863 B15168.30;45935 B15168.31;46019 B15168.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12894 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1448161) 67108864, degreeTerms% "12894 1;12896 -1;25907 -1;28615 -1;29221 -1;33466 -1;32661 -1;35370 -1;38922 -1;39552 -1;33135 -1;38408 -1;36014 -1;39964 -1;43933 -1;44060 -1;44322 -1;44425 -1;37311 -1;41038 -1;41578 -1;45210 -1;41214 -1;41686 -1;45426 -1;45501 -1;42070 -1;45650 -1;42933 -1;45752 -1;45795 -1;45863 -1;45935 -1;46019 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12896 B15168.0;25907 B15168.49;28615 B15168.50;29221 B15168.51;33466 B15168.52;32661 B15168.9;35370 B15168.10;38922 B15168.65;39552 B15168.12;33135 B15168.37;38408 B15168.38;36014 B15168.39;39964 B15168.40;43933 B15168.13;44060 B15168.14;44322 B15168.15;44425 B15168.16;37311 B15168.53;41038 B15168.54;41578 B15168.55;45210 B15168.56;41214 B15168.25;41686 B15168.26;45426 B15168.66;45501 B15168.28;42070 B15168.67;45650 B15168.46;42933 B15168.47;45752 B15168.48;45795 B15168.29;45863 B15168.30;45935 B15168.31;46019 B15168.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12894 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1198283) 67108864, degreeTerms% "12894 1;12895 -1;30443 -1;32387 -1;38468 -1;44843 -1;32868 -1;35510 -1;44898 -1;44971 -1;37259 -1;41000 -1;41562 -1;45200 -1;41211 -1;41644 -1;45413 -1;45490 -1;37311 -1;41038 -1;41578 -1;45210 -1;41214 -1;41686 -1;45426 -1;45501 -1;42070 -1;45650 -1;42933 -1;45752 -1;45795 -1;45863 -1;45935 -1;46019 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12895 B15168.0;30443 B15168.57;32387 B15168.58;38468 B15168.59;44843 B15168.60;32868 B15168.17;35510 B15168.18;44898 B15168.19;44971 B15168.20;37259 B15168.41;41000 B15168.42;41562 B15168.43;45200 B15168.44;41211 B15168.21;41644 B15168.22;45413 B15168.23;45490 B15168.24;37311 B15168.53;41038 B15168.54;41578 B15168.55;45210 B15168.56;41214 B15168.25;41686 B15168.26;45426 B15168.66;45501 B15168.28;42070 B15168.67;45650 B15168.46;42933 B15168.47;45752 B15168.48;45795 B15168.29;45863 B15168.30;45935 B15168.31;46019 B15168.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12901 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-78335) 67108864, degreeTerms% "12901 1;12907 -1;22370 -1;23814 -1;25497 -1;32916 -1;28597 -1;33458 -1;35351 -1;39533 -1;28616 -1;33468 -1;35375 -1;39554 -1;38409 -1;39971 -1;44061 -1;44426 -1;32383 -1;44842 -1;35511 -1;44975 -1;41002 -1;45201 -1;41649 -1;45491 -1;41040 -1;45211 -1;41691 -1;45502 -1;45651 -1;45753 -1;45864 -1;46020 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12907 B15168.0;22370 B15168.61;23814 B15168.62;25497 B15168.2;32916 B15168.4;28597 B15168.34;33458 B15168.36;35351 B15168.6;39533 B15168.8;28616 B15168.50;33468 B15168.52;35375 B15168.10;39554 B15168.12;38409 B15168.38;39971 B15168.40;44061 B15168.14;44426 B15168.16;32383 B15168.58;44842 B15168.60;35511 B15168.18;44975 B15168.20;41002 B15168.42;45201 B15168.44;41649 B15168.22;45491 B15168.24;41040 B15168.54;45211 B15168.56;41691 B15168.26;45502 B15168.28;45651 B15168.46;45753 B15168.48;45864 B15168.30;46020 B15168.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12901 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (44369) 33554432, degreeTerms% "12901 1;12906 -1;22933 -1;23814 -1;31362 -1;32916 -1;29226 -1;33458 -1;38923 -1;39533 -1;29230 -1;33468 -1;38932 -1;39554 -1;36008 -1;39971 -1;44323 -1;44426 -1;38453 -1;44842 -1;44903 -1;44975 -1;41551 -1;45201 -1;45419 -1;45491 -1;41554 -1;45211 -1;45427 -1;45502 -1;42919 -1;45753 -1;45936 -1;46020 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12906 B15168.0;22933 B15168.63;23814 B15168.62;31362 B15168.64;32916 B15168.4;29226 B15168.35;33458 B15168.36;38923 B15168.7;39533 B15168.8;29230 B15168.51;33468 B15168.52;38932 B15168.11;39554 B15168.12;36008 B15168.39;39971 B15168.40;44323 B15168.15;44426 B15168.16;38453 B15168.59;44842 B15168.60;44903 B15168.19;44975 B15168.20;41551 B15168.68;45201 B15168.44;45419 B15168.23;45491 B15168.24;41554 B15168.55;45211 B15168.56;45427 B15168.66;45502 B15168.28;42919 B15168.47;45753 B15168.48;45936 B15168.31;46020 B15168.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12901 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (319151) 33554432, degreeTerms% "12901 1;12905 -1;24356 -1;25497 -1;31362 -1;32916 -1;32686 -1;35351 -1;38923 -1;39533 -1;32706 -1;35375 -1;38932 -1;39554 -1;43934 -1;44061 -1;44323 -1;44426 -1;32886 -1;35511 -1;44903 -1;44975 -1;41235 -1;41649 -1;45419 -1;45491 -1;41253 -1;41691 -1;45427 -1;45502 -1;45807 -1;45864 -1;45936 -1;46020 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12905 B15168.0;24356 B15168.1;25497 B15168.2;31362 B15168.64;32916 B15168.4;32686 B15168.5;35351 B15168.6;38923 B15168.7;39533 B15168.8;32706 B15168.9;35375 B15168.10;38932 B15168.11;39554 B15168.12;43934 B15168.13;44061 B15168.14;44323 B15168.15;44426 B15168.16;32886 B15168.17;35511 B15168.18;44903 B15168.19;44975 B15168.20;41235 B15168.21;41649 B15168.22;45419 B15168.23;45491 B15168.24;41253 B15168.25;41691 B15168.26;45427 B15168.66;45502 B15168.28;45807 B15168.69;45864 B15168.30;45936 B15168.31;46020 B15168.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12901 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-31939) 2097152, degreeTerms% "12901 1;12904 -1;25873 -1;28597 -1;29226 -1;33458 -1;32686 -1;35351 -1;38923 -1;39533 -1;33134 -1;38409 -1;36008 -1;39971 -1;43934 -1;44061 -1;44323 -1;44426 -1;37255 -1;41002 -1;41551 -1;45201 -1;41235 -1;41649 -1;45419 -1;45491 -1;42068 -1;45651 -1;42919 -1;45753 -1;45807 -1;45864 -1;45936 -1;46020 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12904 B15168.0;25873 B15168.33;28597 B15168.34;29226 B15168.35;33458 B15168.36;32686 B15168.5;35351 B15168.6;38923 B15168.7;39533 B15168.8;33134 B15168.37;38409 B15168.38;36008 B15168.39;39971 B15168.40;43934 B15168.13;44061 B15168.14;44323 B15168.15;44426 B15168.16;37255 B15168.41;41002 B15168.42;41551 B15168.68;45201 B15168.44;41235 B15168.21;41649 B15168.22;45419 B15168.23;45491 B15168.24;42068 B15168.67;45651 B15168.46;42919 B15168.47;45753 B15168.48;45807 B15168.69;45864 B15168.30;45936 B15168.31;46020 B15168.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12901 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-894999) 67108864, degreeTerms% "12901 1;12903 -1;25908 -1;28616 -1;29230 -1;33468 -1;32706 -1;35375 -1;38932 -1;39554 -1;33134 -1;38409 -1;36008 -1;39971 -1;43934 -1;44061 -1;44323 -1;44426 -1;37298 -1;41040 -1;41554 -1;45211 -1;41253 -1;41691 -1;45427 -1;45502 -1;42068 -1;45651 -1;42919 -1;45753 -1;45807 -1;45864 -1;45936 -1;46020 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12903 B15168.0;25908 B15168.49;28616 B15168.50;29230 B15168.51;33468 B15168.52;32706 B15168.9;35375 B15168.10;38932 B15168.11;39554 B15168.12;33134 B15168.37;38409 B15168.38;36008 B15168.39;39971 B15168.40;43934 B15168.13;44061 B15168.14;44323 B15168.15;44426 B15168.16;37298 B15168.53;41040 B15168.54;41554 B15168.55;45211 B15168.56;41253 B15168.25;41691 B15168.26;45427 B15168.66;45502 B15168.28;42068 B15168.67;45651 B15168.46;42919 B15168.47;45753 B15168.48;45807 B15168.69;45864 B15168.30;45936 B15168.31;46020 B15168.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12901 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-169257) 8388608, degreeTerms% "12901 1;12902 -1;30427 -1;32383 -1;38453 -1;44842 -1;32886 -1;35511 -1;44903 -1;44975 -1;37255 -1;41002 -1;41551 -1;45201 -1;41235 -1;41649 -1;45419 -1;45491 -1;37298 -1;41040 -1;41554 -1;45211 -1;41253 -1;41691 -1;45427 -1;45502 -1;42068 -1;45651 -1;42919 -1;45753 -1;45807 -1;45864 -1;45936 -1;46020 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12902 B15168.0;30427 B15168.57;32383 B15168.58;38453 B15168.59;44842 B15168.60;32886 B15168.17;35511 B15168.18;44903 B15168.19;44975 B15168.20;37255 B15168.41;41002 B15168.42;41551 B15168.68;45201 B15168.44;41235 B15168.21;41649 B15168.22;45419 B15168.23;45491 B15168.24;37298 B15168.53;41040 B15168.54;41554 B15168.55;45211 B15168.56;41253 B15168.25;41691 B15168.26;45427 B15168.66;45502 B15168.28;42068 B15168.67;45651 B15168.46;42919 B15168.47;45753 B15168.48;45807 B15168.69;45864 B15168.30;45936 B15168.31;46020 B15168.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15168
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15184

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12908 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1406387) 67108864, degreeTerms% "12908 1;12914 -1;22371 -1;23815 -1;25494 -1;32917 -1;28593 -1;33459 -1;35347 -1;39534 -1;28617 -1;33472 -1;35371 -1;39557 -1;38411 -1;39983 -1;44062 -1;44430 -1;32385 -1;44845 -1;35508 -1;44970 -1;40997 -1;45204 -1;41642 -1;45492 -1;41039 -1;45216 -1;41687 -1;45504 -1;45652 -1;45754 -1;45865 -1;46021 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12914 B15168.0;22371 B15168.61;23815 B15168.62;25494 B15168.2;32917 B15168.4;28593 B15168.34;33459 B15168.36;35347 B15168.6;39534 B15168.8;28617 B15168.50;33472 B15168.52;35371 B15168.10;39557 B15168.12;38411 B15168.38;39983 B15168.40;44062 B15168.14;44430 B15168.16;32385 B15168.58;44845 B15168.60;35508 B15168.18;44970 B15168.20;40997 B15168.42;45204 B15168.44;41642 B15168.22;45492 B15168.24;41039 B15168.54;45216 B15168.56;41687 B15168.26;45504 B15168.28;45652 B15168.46;45754 B15168.48;45865 B15168.30;46021 B15168.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12908 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2093439) 67108864, degreeTerms% "12908 1;12913 -1;22946 -1;23815 -1;31368 -1;32917 -1;29243 -1;33459 -1;38924 -1;39534 -1;29265 -1;33472 -1;38935 -1;39557 -1;36023 -1;39983 -1;44325 -1;44430 -1;38489 -1;44845 -1;44897 -1;44970 -1;41559 -1;45204 -1;45411 -1;45492 -1;41583 -1;45216 -1;45429 -1;45504 -1;42942 -1;45754 -1;45937 -1;46021 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12913 B15168.0;22946 B15168.63;23815 B15168.62;31368 B15168.3;32917 B15168.4;29243 B15168.35;33459 B15168.36;38924 B15168.7;39534 B15168.8;29265 B15168.51;33472 B15168.52;38935 B15168.11;39557 B15168.12;36023 B15168.39;39983 B15168.40;44325 B15168.15;44430 B15168.16;38489 B15168.59;44845 B15168.60;44897 B15168.19;44970 B15168.20;41559 B15168.43;45204 B15168.44;45411 B15168.23;45492 B15168.24;41583 B15168.55;45216 B15168.56;45429 B15168.66;45504 B15168.28;42942 B15168.47;45754 B15168.48;45937 B15168.31;46021 B15168.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12908 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1244271) 67108864, degreeTerms% "12908 1;12912 -1;24337 -1;25494 -1;31368 -1;32917 -1;32646 -1;35347 -1;38924 -1;39534 -1;32670 -1;35371 -1;38935 -1;39557 -1;43935 -1;44062 -1;44325 -1;44430 -1;32859 -1;35508 -1;44897 -1;44970 -1;41190 -1;41642 -1;45411 -1;45492 -1;41223 -1;41687 -1;45429 -1;45504 -1;45785 -1;45865 -1;45937 -1;46021 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12912 B15168.0;24337 B15168.1;25494 B15168.2;31368 B15168.3;32917 B15168.4;32646 B15168.5;35347 B15168.6;38924 B15168.7;39534 B15168.8;32670 B15168.9;35371 B15168.10;38935 B15168.11;39557 B15168.12;43935 B15168.13;44062 B15168.14;44325 B15168.15;44430 B15168.16;32859 B15168.17;35508 B15168.18;44897 B15168.19;44970 B15168.20;41190 B15168.21;41642 B15168.22;45411 B15168.23;45492 B15168.24;41223 B15168.25;41687 B15168.26;45429 B15168.66;45504 B15168.28;45785 B15168.29;45865 B15168.30;45937 B15168.31;46021 B15168.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12908 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1096781) 67108864, degreeTerms% "12908 1;12911 -1;25866 -1;28593 -1;29243 -1;33459 -1;32646 -1;35347 -1;38924 -1;39534 -1;33128 -1;38411 -1;36023 -1;39983 -1;43935 -1;44062 -1;44325 -1;44430 -1;37251 -1;40997 -1;41559 -1;45204 -1;41190 -1;41642 -1;45411 -1;45492 -1;42065 -1;45652 -1;42942 -1;45754 -1;45785 -1;45865 -1;45937 -1;46021 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12911 B15168.0;25866 B15168.33;28593 B15168.34;29243 B15168.35;33459 B15168.36;32646 B15168.5;35347 B15168.6;38924 B15168.7;39534 B15168.8;33128 B15168.37;38411 B15168.38;36023 B15168.39;39983 B15168.40;43935 B15168.13;44062 B15168.14;44325 B15168.15;44430 B15168.16;37251 B15168.41;40997 B15168.42;41559 B15168.43;45204 B15168.44;41190 B15168.21;41642 B15168.22;45411 B15168.23;45492 B15168.24;42065 B15168.45;45652 B15168.46;42942 B15168.47;45754 B15168.48;45785 B15168.29;45865 B15168.30;45937 B15168.31;46021 B15168.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12908 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-786089) 33554432, degreeTerms% "12908 1;12910 -1;25909 -1;28617 -1;29265 -1;33472 -1;32670 -1;35371 -1;38935 -1;39557 -1;33128 -1;38411 -1;36023 -1;39983 -1;43935 -1;44062 -1;44325 -1;44430 -1;37312 -1;41039 -1;41583 -1;45216 -1;41223 -1;41687 -1;45429 -1;45504 -1;42065 -1;45652 -1;42942 -1;45754 -1;45785 -1;45865 -1;45937 -1;46021 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12910 B15168.0;25909 B15168.49;28617 B15168.50;29265 B15168.51;33472 B15168.52;32670 B15168.9;35371 B15168.10;38935 B15168.11;39557 B15168.12;33128 B15168.37;38411 B15168.38;36023 B15168.39;39983 B15168.40;43935 B15168.13;44062 B15168.14;44325 B15168.15;44430 B15168.16;37312 B15168.53;41039 B15168.54;41583 B15168.55;45216 B15168.56;41223 B15168.25;41687 B15168.26;45429 B15168.66;45504 B15168.28;42065 B15168.45;45652 B15168.46;42942 B15168.47;45754 B15168.48;45785 B15168.29;45865 B15168.30;45937 B15168.31;46021 B15168.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12908 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1884603) 67108864, degreeTerms% "12908 1;12909 -1;30441 -1;32385 -1;38489 -1;44845 -1;32859 -1;35508 -1;44897 -1;44970 -1;37251 -1;40997 -1;41559 -1;45204 -1;41190 -1;41642 -1;45411 -1;45492 -1;37312 -1;41039 -1;41583 -1;45216 -1;41223 -1;41687 -1;45429 -1;45504 -1;42065 -1;45652 -1;42942 -1;45754 -1;45785 -1;45865 -1;45937 -1;46021 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12909 B15168.0;30441 B15168.57;32385 B15168.58;38489 B15168.59;44845 B15168.60;32859 B15168.17;35508 B15168.18;44897 B15168.19;44970 B15168.20;37251 B15168.41;40997 B15168.42;41559 B15168.43;45204 B15168.44;41190 B15168.21;41642 B15168.22;45411 B15168.23;45492 B15168.24;37312 B15168.53;41039 B15168.54;41583 B15168.55;45216 B15168.56;41223 B15168.25;41687 B15168.26;45429 B15168.66;45504 B15168.28;42065 B15168.45;45652 B15168.46;42942 B15168.47;45754 B15168.48;45785 B15168.29;45865 B15168.30;45937 B15168.31;46021 B15168.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12915 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1357819) 67108864, degreeTerms% "12915 1;12921 -1;22372 -1;23816 -1;25495 -1;32918 -1;28598 -1;33462 -1;35349 -1;39536 -1;28612 -1;33469 -1;35369 -1;39555 -1;38413 -1;39985 -1;44063 -1;44431 -1;32386 -1;44846 -1;35509 -1;44972 -1;41001 -1;45206 -1;41645 -1;45493 -1;41035 -1;45214 -1;41684 -1;45503 -1;45653 -1;45755 -1;45866 -1;46022 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12921 B15168.0;22372 B15168.61;23816 B15168.62;25495 B15168.2;32918 B15168.4;28598 B15168.34;33462 B15168.36;35349 B15168.6;39536 B15168.8;28612 B15168.50;33469 B15168.52;35369 B15168.10;39555 B15168.12;38413 B15168.38;39985 B15168.40;44063 B15168.14;44431 B15168.16;32386 B15168.58;44846 B15168.60;35509 B15168.18;44972 B15168.20;41001 B15168.42;45206 B15168.44;41645 B15168.22;45493 B15168.24;41035 B15168.54;45214 B15168.56;41684 B15168.26;45503 B15168.28;45653 B15168.46;45755 B15168.48;45866 B15168.30;46022 B15168.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12915 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2067853) 67108864, degreeTerms% "12915 1;12920 -1;22947 -1;23816 -1;31369 -1;32918 -1;29247 -1;33462 -1;38926 -1;39536 -1;29256 -1;33469 -1;38933 -1;39555 -1;36025 -1;39985 -1;44326 -1;44431 -1;38491 -1;44846 -1;44900 -1;44972 -1;41567 -1;45206 -1;45414 -1;45493 -1;41574 -1;45214 -1;45428 -1;45503 -1;42945 -1;45755 -1;45938 -1;46022 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12920 B15168.0;22947 B15168.63;23816 B15168.62;31369 B15168.3;32918 B15168.4;29247 B15168.35;33462 B15168.36;38926 B15168.7;39536 B15168.8;29256 B15168.51;33469 B15168.52;38933 B15168.11;39555 B15168.12;36025 B15168.39;39985 B15168.40;44326 B15168.15;44431 B15168.16;38491 B15168.59;44846 B15168.60;44900 B15168.19;44972 B15168.20;41567 B15168.43;45206 B15168.44;45414 B15168.23;45493 B15168.24;41574 B15168.70;45214 B15168.56;45428 B15168.66;45503 B15168.28;42945 B15168.47;45755 B15168.48;45938 B15168.31;46022 B15168.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12915 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1854657) 67108864, degreeTerms% "12915 1;12919 -1;24338 -1;25495 -1;31369 -1;32918 -1;32665 -1;35349 -1;38926 -1;39536 -1;32651 -1;35369 -1;38933 -1;39555 -1;43936 -1;44063 -1;44326 -1;44431 -1;32860 -1;35509 -1;44900 -1;44972 -1;41220 -1;41645 -1;45414 -1;45493 -1;41193 -1;41684 -1;45428 -1;45503 -1;45786 -1;45866 -1;45938 -1;46022 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12919 B15168.0;24338 B15168.71;25495 B15168.2;31369 B15168.3;32918 B15168.4;32665 B15168.5;35349 B15168.6;38926 B15168.7;39536 B15168.8;32651 B15168.9;35369 B15168.10;38933 B15168.11;39555 B15168.12;43936 B15168.13;44063 B15168.14;44326 B15168.15;44431 B15168.16;32860 B15168.72;35509 B15168.18;44900 B15168.19;44972 B15168.20;41220 B15168.21;41645 B15168.22;45414 B15168.23;45493 B15168.24;41193 B15168.25;41684 B15168.26;45428 B15168.66;45503 B15168.28;45786 B15168.73;45866 B15168.30;45938 B15168.31;46022 B15168.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12915 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-800865) 33554432, degreeTerms% "12915 1;12918 -1;25874 -1;28598 -1;29247 -1;33462 -1;32665 -1;35349 -1;38926 -1;39536 -1;33131 -1;38413 -1;36025 -1;39985 -1;43936 -1;44063 -1;44326 -1;44431 -1;37260 -1;41001 -1;41567 -1;45206 -1;41220 -1;41645 -1;45414 -1;45493 -1;42067 -1;45653 -1;42945 -1;45755 -1;45786 -1;45866 -1;45938 -1;46022 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12918 B15168.0;25874 B15168.33;28598 B15168.34;29247 B15168.35;33462 B15168.36;32665 B15168.5;35349 B15168.6;38926 B15168.7;39536 B15168.8;33131 B15168.37;38413 B15168.38;36025 B15168.39;39985 B15168.40;43936 B15168.13;44063 B15168.14;44326 B15168.15;44431 B15168.16;37260 B15168.41;41001 B15168.42;41567 B15168.43;45206 B15168.44;41220 B15168.21;41645 B15168.22;45414 B15168.23;45493 B15168.24;42067 B15168.45;45653 B15168.46;42945 B15168.47;45755 B15168.48;45786 B15168.73;45866 B15168.30;45938 B15168.31;46022 B15168.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12915 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1513931) 67108864, degreeTerms% "12915 1;12917 -1;25879 -1;28612 -1;29256 -1;33469 -1;32651 -1;35369 -1;38933 -1;39555 -1;33131 -1;38413 -1;36025 -1;39985 -1;43936 -1;44063 -1;44326 -1;44431 -1;37268 -1;41035 -1;41574 -1;45214 -1;41193 -1;41684 -1;45428 -1;45503 -1;42067 -1;45653 -1;42945 -1;45755 -1;45786 -1;45866 -1;45938 -1;46022 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12917 B15168.0;25879 B15168.49;28612 B15168.50;29256 B15168.51;33469 B15168.52;32651 B15168.9;35369 B15168.10;38933 B15168.11;39555 B15168.12;33131 B15168.37;38413 B15168.38;36025 B15168.39;39985 B15168.40;43936 B15168.13;44063 B15168.14;44326 B15168.15;44431 B15168.16;37268 B15168.53;41035 B15168.54;41574 B15168.70;45214 B15168.56;41193 B15168.25;41684 B15168.26;45428 B15168.66;45503 B15168.28;42067 B15168.45;45653 B15168.46;42945 B15168.47;45755 B15168.48;45786 B15168.73;45866 B15168.30;45938 B15168.31;46022 B15168.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12915 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3907141) 67108864, degreeTerms% "12915 1;12916 -1;30442 -1;32386 -1;38491 -1;44846 -1;32860 -1;35509 -1;44900 -1;44972 -1;37260 -1;41001 -1;41567 -1;45206 -1;41220 -1;41645 -1;45414 -1;45493 -1;37268 -1;41035 -1;41574 -1;45214 -1;41193 -1;41684 -1;45428 -1;45503 -1;42067 -1;45653 -1;42945 -1;45755 -1;45786 -1;45866 -1;45938 -1;46022 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12916 B15168.0;30442 B15168.57;32386 B15168.58;38491 B15168.59;44846 B15168.60;32860 B15168.72;35509 B15168.18;44900 B15168.19;44972 B15168.20;37260 B15168.41;41001 B15168.42;41567 B15168.43;45206 B15168.44;41220 B15168.21;41645 B15168.22;45414 B15168.23;45493 B15168.24;37268 B15168.53;41035 B15168.54;41574 B15168.70;45214 B15168.56;41193 B15168.25;41684 B15168.26;45428 B15168.66;45503 B15168.28;42067 B15168.45;45653 B15168.46;42945 B15168.47;45755 B15168.48;45786 B15168.73;45866 B15168.30;45938 B15168.31;46022 B15168.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12922 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-577265) 67108864, degreeTerms% "12922 1;12928 -1;22373 -1;23817 -1;25498 -1;32920 -1;28594 -1;33460 -1;35350 -1;39538 -1;28613 -1;33470 -1;35373 -1;39559 -1;38410 -1;39981 -1;44064 -1;44432 -1;32388 -1;44847 -1;35512 -1;44973 -1;40999 -1;45205 -1;41647 -1;45494 -1;41037 -1;45215 -1;41689 -1;45505 -1;45654 -1;45756 -1;45867 -1;46023 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12928 B15168.0;22373 B15168.61;23817 B15168.62;25498 B15168.2;32920 B15168.4;28594 B15168.34;33460 B15168.36;35350 B15168.6;39538 B15168.8;28613 B15168.50;33470 B15168.52;35373 B15168.10;39559 B15168.12;38410 B15168.38;39981 B15168.40;44064 B15168.14;44432 B15168.16;32388 B15168.58;44847 B15168.60;35512 B15168.18;44973 B15168.20;40999 B15168.42;45205 B15168.44;41647 B15168.22;45494 B15168.24;41037 B15168.54;45215 B15168.56;41689 B15168.26;45505 B15168.28;45654 B15168.46;45756 B15168.48;45867 B15168.30;46023 B15168.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12922 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-386289) 67108864, degreeTerms% "12922 1;12927 -1;22945 -1;23817 -1;31371 -1;32920 -1;29242 -1;33460 -1;38928 -1;39538 -1;29251 -1;33470 -1;38937 -1;39559 -1;36019 -1;39981 -1;44327 -1;44432 -1;38486 -1;44847 -1;44901 -1;44973 -1;41547 -1;45205 -1;45416 -1;45494 -1;41556 -1;45215 -1;45430 -1;45505 -1;42937 -1;45756 -1;45939 -1;46023 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12927 B15168.0;22945 B15168.63;23817 B15168.62;31371 B15168.3;32920 B15168.4;29242 B15168.35;33460 B15168.36;38928 B15168.7;39538 B15168.8;29251 B15168.51;33470 B15168.52;38937 B15168.11;39559 B15168.12;36019 B15168.39;39981 B15168.40;44327 B15168.15;44432 B15168.16;38486 B15168.59;44847 B15168.60;44901 B15168.19;44973 B15168.20;41547 B15168.43;45205 B15168.44;45416 B15168.23;45494 B15168.24;41556 B15168.70;45215 B15168.56;45430 B15168.66;45505 B15168.28;42937 B15168.47;45756 B15168.48;45939 B15168.31;46023 B15168.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12922 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-849153) 67108864, degreeTerms% "12922 1;12926 -1;24357 -1;25498 -1;31371 -1;32920 -1;32681 -1;35350 -1;38928 -1;39538 -1;32691 -1;35373 -1;38937 -1;39559 -1;43938 -1;44064 -1;44327 -1;44432 -1;32896 -1;35512 -1;44901 -1;44973 -1;41233 -1;41647 -1;45416 -1;45494 -1;41251 -1;41689 -1;45430 -1;45505 -1;45808 -1;45867 -1;45939 -1;46023 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12926 B15168.0;24357 B15168.1;25498 B15168.2;31371 B15168.3;32920 B15168.4;32681 B15168.5;35350 B15168.6;38928 B15168.7;39538 B15168.8;32691 B15168.9;35373 B15168.10;38937 B15168.11;39559 B15168.12;43938 B15168.13;44064 B15168.14;44327 B15168.15;44432 B15168.16;32896 B15168.17;35512 B15168.18;44901 B15168.19;44973 B15168.20;41233 B15168.21;41647 B15168.22;45416 B15168.23;45494 B15168.24;41251 B15168.25;41689 B15168.26;45430 B15168.66;45505 B15168.28;45808 B15168.69;45867 B15168.30;45939 B15168.31;46023 B15168.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12922 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-765715) 67108864, degreeTerms% "12922 1;12925 -1;25867 -1;28594 -1;29242 -1;33460 -1;32681 -1;35350 -1;38928 -1;39538 -1;33120 -1;38410 -1;36019 -1;39981 -1;43938 -1;44064 -1;44327 -1;44432 -1;37252 -1;40999 -1;41547 -1;45205 -1;41233 -1;41647 -1;45416 -1;45494 -1;42059 -1;45654 -1;42937 -1;45756 -1;45808 -1;45867 -1;45939 -1;46023 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12925 B15168.0;25867 B15168.33;28594 B15168.34;29242 B15168.35;33460 B15168.36;32681 B15168.5;35350 B15168.6;38928 B15168.7;39538 B15168.8;33120 B15168.37;38410 B15168.38;36019 B15168.39;39981 B15168.40;43938 B15168.13;44064 B15168.14;44327 B15168.15;44432 B15168.16;37252 B15168.41;40999 B15168.42;41547 B15168.43;45205 B15168.44;41233 B15168.21;41647 B15168.22;45416 B15168.23;45494 B15168.24;42059 B15168.67;45654 B15168.46;42937 B15168.47;45756 B15168.48;45808 B15168.69;45867 B15168.30;45939 B15168.31;46023 B15168.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15184
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15200

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12922 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-650461) 67108864, degreeTerms% "12922 1;12924 -1;25887 -1;28613 -1;29251 -1;33470 -1;32691 -1;35373 -1;38937 -1;39559 -1;33120 -1;38410 -1;36019 -1;39981 -1;43938 -1;44064 -1;44327 -1;44432 -1;37277 -1;41037 -1;41556 -1;45215 -1;41251 -1;41689 -1;45430 -1;45505 -1;42059 -1;45654 -1;42937 -1;45756 -1;45808 -1;45867 -1;45939 -1;46023 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12924 B15168.0;25887 B15168.49;28613 B15168.50;29251 B15168.51;33470 B15168.52;32691 B15168.9;35373 B15168.10;38937 B15168.11;39559 B15168.12;33120 B15168.37;38410 B15168.38;36019 B15168.39;39981 B15168.40;43938 B15168.13;44064 B15168.14;44327 B15168.15;44432 B15168.16;37277 B15168.53;41037 B15168.54;41556 B15168.70;45215 B15168.56;41251 B15168.25;41689 B15168.26;45430 B15168.66;45505 B15168.28;42059 B15168.67;45654 B15168.46;42937 B15168.47;45756 B15168.48;45808 B15168.69;45867 B15168.30;45939 B15168.31;46023 B15168.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12922 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-729543) 67108864, degreeTerms% "12922 1;12923 -1;30444 -1;32388 -1;38486 -1;44847 -1;32896 -1;35512 -1;44901 -1;44973 -1;37252 -1;40999 -1;41547 -1;45205 -1;41233 -1;41647 -1;45416 -1;45494 -1;37277 -1;41037 -1;41556 -1;45215 -1;41251 -1;41689 -1;45430 -1;45505 -1;42059 -1;45654 -1;42937 -1;45756 -1;45808 -1;45867 -1;45939 -1;46023 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12923 B15168.0;30444 B15168.57;32388 B15168.58;38486 B15168.59;44847 B15168.60;32896 B15168.17;35512 B15168.18;44901 B15168.19;44973 B15168.20;37252 B15168.41;40999 B15168.42;41547 B15168.43;45205 B15168.44;41233 B15168.21;41647 B15168.22;45416 B15168.23;45494 B15168.24;37277 B15168.53;41037 B15168.54;41556 B15168.70;45215 B15168.56;41251 B15168.25;41689 B15168.26;45430 B15168.66;45505 B15168.28;42059 B15168.67;45654 B15168.46;42937 B15168.47;45756 B15168.48;45808 B15168.69;45867 B15168.30;45939 B15168.31;46023 B15168.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12929 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (554233) 33554432, degreeTerms% "12929 1;12934 -1;22374 -1;23818 -1;25499 -1;32929 -1;28618 -2;33482 -2;35360 -2;39560 -2;38422 -1;39991 -1;44066 -1;44433 -1;32370 -1;44831 -1;35498 -1;44986 -1;41004 -2;45217 -2;41650 -2;45506 -2;45655 -1;45757 -1;45868 -1;46024 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12934 B15168.0;22374 B15168.61;23818 B15168.62;25499 B15168.2;32929 B15168.4;28618 B15168.34;33482 B15168.36;35360 B15168.6;39560 B15168.8;28618 B15168.50;33482 B15168.52;35360 B15168.10;39560 B15168.12;38422 B15168.38;39991 B15168.40;44066 B15168.14;44433 B15168.16;32370 B15168.58;44831 B15168.60;35498 B15168.18;44986 B15168.20;41004 B15168.42;45217 B15168.44;41650 B15168.22;45506 B15168.24;41004 B15168.54;45217 B15168.56;41650 B15168.26;45506 B15168.28;45655 B15168.46;45757 B15168.48;45868 B15168.30;46024 B15168.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12929 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-549795) 33554432, degreeTerms% "12929 1;12933 -1;22948 -1;23818 -1;31372 -1;32929 -1;29266 -2;33482 -2;38938 -2;39560 -2;36032 -1;39991 -1;44328 -1;44433 -1;38476 -1;44831 -1;44913 -1;44986 -1;41582 -2;45217 -2;45420 -2;45506 -2;42951 -1;45757 -1;45940 -1;46024 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12933 B15168.0;22948 B15168.63;23818 B15168.62;31372 B15168.3;32929 B15168.4;29266 B15168.35;33482 B15168.36;38938 B15168.7;39560 B15168.8;29266 B15168.51;33482 B15168.52;38938 B15168.11;39560 B15168.12;36032 B15168.39;39991 B15168.40;44328 B15168.15;44433 B15168.16;38476 B15168.59;44831 B15168.60;44913 B15168.19;44986 B15168.20;41582 B15168.43;45217 B15168.44;45420 B15168.23;45506 B15168.24;41582 B15168.70;45217 B15168.56;45420 B15168.27;45506 B15168.28;42951 B15168.47;45757 B15168.48;45940 B15168.31;46024 B15168.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12929 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (39675) 33554432, degreeTerms% "12929 1;12932 -1;24358 -1;25499 -1;31372 -1;32929 -1;32702 -2;35360 -2;38938 -2;39560 -2;43941 -1;44066 -1;44328 -1;44433 -1;32878 -1;35498 -1;44913 -1;44986 -1;41236 -2;41650 -2;45420 -2;45506 -2;45800 -1;45868 -1;45940 -1;46024 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12932 B15168.0;24358 B15168.1;25499 B15168.2;31372 B15168.3;32929 B15168.4;32702 B15168.5;35360 B15168.6;38938 B15168.7;39560 B15168.8;32702 B15168.9;35360 B15168.10;38938 B15168.11;39560 B15168.12;43941 B15168.13;44066 B15168.14;44328 B15168.15;44433 B15168.16;32878 B15168.17;35498 B15168.18;44913 B15168.19;44986 B15168.20;41236 B15168.21;41650 B15168.22;45420 B15168.23;45506 B15168.24;41236 B15168.25;41650 B15168.26;45420 B15168.27;45506 B15168.28;45800 B15168.29;45868 B15168.30;45940 B15168.31;46024 B15168.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12929 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-590039) 67108864, degreeTerms% "12929 1;12931 -1;25910 -1;28618 -1;29266 -1;33482 -1;32702 -1;35360 -1;38938 -1;39560 -1;33160 -1;38422 -1;36032 -1;39991 -1;43941 -1;44066 -1;44328 -1;44433 -1;37288 -1;41004 -1;41582 -1;45217 -1;41236 -1;41650 -1;45420 -1;45506 -1;42083 -1;45655 -1;42951 -1;45757 -1;45800 -1;45868 -1;45940 -1;46024 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12931 B15168.74;25910 B15168.33;28618 B15168.34;29266 B15168.35;33482 B15168.36;32702 B15168.5;35360 B15168.6;38938 B15168.7;39560 B15168.8;33160 B15168.37;38422 B15168.38;36032 B15168.39;39991 B15168.40;43941 B15168.13;44066 B15168.14;44328 B15168.15;44433 B15168.16;37288 B15168.41;41004 B15168.42;41582 B15168.43;45217 B15168.44;41236 B15168.21;41650 B15168.22;45420 B15168.23;45506 B15168.24;42083 B15168.45;45655 B15168.46;42951 B15168.47;45757 B15168.48;45800 B15168.29;45868 B15168.30;45940 B15168.31;46024 B15168.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-590039) 67108864, degreeTerms% "12929 1;12931 -1;25910 -1;28618 -1;29266 -1;33482 -1;32702 -1;35360 -1;38938 -1;39560 -1;33160 -1;38422 -1;36032 -1;39991 -1;43941 -1;44066 -1;44328 -1;44433 -1;37288 -1;41004 -1;41582 -1;45217 -1;41236 -1;41650 -1;45420 -1;45506 -1;42083 -1;45655 -1;42951 -1;45757 -1;45800 -1;45868 -1;45940 -1;46024 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12929 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (172639) 67108864, degreeTerms% "12929 1;12930 -1;30417 -1;32370 -1;38476 -1;44831 -1;32878 -1;35498 -1;44913 -1;44986 -1;37288 -2;41004 -2;41582 -2;45217 -2;41236 -2;41650 -2;45420 -2;45506 -2;42083 -1;45655 -1;42951 -1;45757 -1;45800 -1;45868 -1;45940 -1;46024 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12930 B15168.0;30417 B15168.57;32370 B15168.58;38476 B15168.59;44831 B15168.60;32878 B15168.17;35498 B15168.18;44913 B15168.19;44986 B15168.20;37288 B15168.41;41004 B15168.42;41582 B15168.43;45217 B15168.44;41236 B15168.21;41650 B15168.22;45420 B15168.23;45506 B15168.24;37288 B15168.53;41004 B15168.54;41582 B15168.70;45217 B15168.56;41236 B15168.25;41650 B15168.26;45420 B15168.27;45506 B15168.28;42083 B15168.45;45655 B15168.46;42951 B15168.47;45757 B15168.48;45800 B15168.29;45868 B15168.30;45940 B15168.31;46024 B15168.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12935 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-16173) 2097152, degreeTerms% "12935 1;12940 -1;22376 -1;23820 -1;25501 -1;32930 -1;28623 -2;33483 -2;35363 -2;39561 -2;38423 -1;39966 -1;44067 -1;44435 -1;32377 -1;44835 -1;35502 -1;44988 -1;41011 -2;45219 -2;41656 -2;45511 -2;45658 -1;45759 -1;45869 -1;46025 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12940 B15168.0;22376 B15168.61;23820 B15168.62;25501 B15168.2;32930 B15168.4;28623 B15168.34;33483 B15168.36;35363 B15168.6;39561 B15168.8;28623 B15168.50;33483 B15168.52;35363 B15168.10;39561 B15168.12;38423 B15168.38;39966 B15168.40;44067 B15168.14;44435 B15168.16;32377 B15168.58;44835 B15168.60;35502 B15168.18;44988 B15168.20;41011 B15168.42;45219 B15168.44;41656 B15168.22;45511 B15168.24;41011 B15168.54;45219 B15168.56;41656 B15168.26;45511 B15168.28;45658 B15168.46;45759 B15168.48;45869 B15168.30;46025 B15168.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12935 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-681625) 67108864, degreeTerms% "12935 1;12939 -1;22928 -1;23820 -1;31356 -1;32930 -1;29222 -2;33483 -2;38923 -2;39561 -2;36017 -1;39966 -1;44323 -1;44435 -1;38465 -1;44835 -1;44908 -1;44988 -1;41580 -2;45219 -2;45424 -2;45511 -2;42935 -1;45759 -1;45941 -1;46025 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12939 B15168.0;22928 B15168.63;23820 B15168.62;31356 B15168.64;32930 B15168.4;29222 B15168.35;33483 B15168.36;38923 B15168.75;39561 B15168.8;29222 B15168.51;33483 B15168.52;38923 B15168.65;39561 B15168.12;36017 B15168.39;39966 B15168.40;44323 B15168.76;44435 B15168.16;38465 B15168.59;44835 B15168.60;44908 B15168.77;44988 B15168.20;41580 B15168.68;45219 B15168.44;45424 B15168.23;45511 B15168.24;41580 B15168.55;45219 B15168.56;45424 B15168.27;45511 B15168.28;42935 B15168.47;45759 B15168.48;45941 B15168.31;46025 B15168.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12935 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (92405) 8388608, degreeTerms% "12935 1;12938 -1;24330 -1;25501 -1;31356 -1;32930 -1;32660 -2;35363 -2;38923 -2;39561 -2;43942 -1;44067 -1;44323 -1;44435 -1;32865 -1;35502 -1;44908 -1;44988 -1;41212 -2;41656 -2;45424 -2;45511 -2;45794 -1;45869 -1;45941 -1;46025 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12938 B15168.0;24330 B15168.1;25501 B15168.2;31356 B15168.64;32930 B15168.4;32660 B15168.5;35363 B15168.6;38923 B15168.75;39561 B15168.8;32660 B15168.9;35363 B15168.10;38923 B15168.65;39561 B15168.12;43942 B15168.13;44067 B15168.14;44323 B15168.76;44435 B15168.16;32865 B15168.17;35502 B15168.18;44908 B15168.77;44988 B15168.20;41212 B15168.21;41656 B15168.22;45424 B15168.23;45511 B15168.24;41212 B15168.25;41656 B15168.26;45424 B15168.27;45511 B15168.28;45794 B15168.29;45869 B15168.30;45941 B15168.31;46025 B15168.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12935 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-366281) 16777216, degreeTerms% "12935 1;12937 -1;25911 -1;28623 -1;29222 -1;33483 -1;32660 -1;35363 -1;38923 -1;39561 -1;33159 -1;38423 -1;36017 -1;39966 -1;43942 -1;44067 -1;44323 -1;44435 -1;37293 -1;41011 -1;41580 -1;45219 -1;41212 -1;41656 -1;45424 -1;45511 -1;42086 -1;45658 -1;42935 -1;45759 -1;45794 -1;45869 -1;45941 -1;46025 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12937 B15168.74;25911 B15168.33;28623 B15168.34;29222 B15168.35;33483 B15168.36;32660 B15168.5;35363 B15168.6;38923 B15168.75;39561 B15168.8;33159 B15168.37;38423 B15168.38;36017 B15168.39;39966 B15168.40;43942 B15168.13;44067 B15168.14;44323 B15168.76;44435 B15168.16;37293 B15168.41;41011 B15168.42;41580 B15168.68;45219 B15168.44;41212 B15168.21;41656 B15168.22;45424 B15168.23;45511 B15168.24;42086 B15168.45;45658 B15168.46;42935 B15168.47;45759 B15168.48;45794 B15168.29;45869 B15168.30;45941 B15168.31;46025 B15168.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-366281) 16777216, degreeTerms% "12935 1;12937 -1;25911 -1;28623 -1;29222 -1;33483 -1;32660 -1;35363 -1;38923 -1;39561 -1;33159 -1;38423 -1;36017 -1;39966 -1;43942 -1;44067 -1;44323 -1;44435 -1;37293 -1;41011 -1;41580 -1;45219 -1;41212 -1;41656 -1;45424 -1;45511 -1;42086 -1;45658 -1;42935 -1;45759 -1;45794 -1;45869 -1;45941 -1;46025 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12935 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-196795) 67108864, degreeTerms% "12935 1;12936 -1;30423 -1;32377 -1;38465 -1;44835 -1;32865 -1;35502 -1;44908 -1;44988 -1;37293 -2;41011 -2;41580 -2;45219 -2;41212 -2;41656 -2;45424 -2;45511 -2;42086 -1;45658 -1;42935 -1;45759 -1;45794 -1;45869 -1;45941 -1;46025 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12936 B15168.0;30423 B15168.57;32377 B15168.58;38465 B15168.59;44835 B15168.60;32865 B15168.17;35502 B15168.18;44908 B15168.77;44988 B15168.20;37293 B15168.41;41011 B15168.42;41580 B15168.68;45219 B15168.44;41212 B15168.21;41656 B15168.22;45424 B15168.23;45511 B15168.24;37293 B15168.53;41011 B15168.54;41580 B15168.55;45219 B15168.56;41212 B15168.25;41656 B15168.26;45424 B15168.27;45511 B15168.28;42086 B15168.45;45658 B15168.46;42935 B15168.47;45759 B15168.48;45794 B15168.29;45869 B15168.30;45941 B15168.31;46025 B15168.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12941 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-221975) 67108864, degreeTerms% "12941 1;12946 -1;22377 -1;23821 -1;25504 -1;32932 -1;28624 -2;33485 -2;35366 -2;39563 -2;38424 -1;39973 -1;44068 -1;44436 -1;32374 -1;44834 -1;35503 -1;44991 -1;41013 -2;45220 -2;41661 -2;45512 -2;45659 -1;45760 -1;45870 -1;46026 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12946 B15168.0;22377 B15168.61;23821 B15168.62;25504 B15168.2;32932 B15168.4;28624 B15168.34;33485 B15168.36;35366 B15168.6;39563 B15168.8;28624 B15168.50;33485 B15168.52;35366 B15168.10;39563 B15168.12;38424 B15168.38;39973 B15168.40;44068 B15168.14;44436 B15168.16;32374 B15168.58;44834 B15168.60;35503 B15168.18;44991 B15168.20;41013 B15168.42;45220 B15168.44;41661 B15168.22;45512 B15168.24;41013 B15168.54;45220 B15168.56;41661 B15168.26;45512 B15168.28;45659 B15168.46;45760 B15168.48;45870 B15168.30;46026 B15168.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12941 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (78835) 67108864, degreeTerms% "12941 1;12945 -1;22934 -1;23821 -1;31363 -1;32932 -1;29231 -2;33485 -2;38939 -2;39563 -2;36010 -1;39973 -1;44329 -1;44436 -1;38450 -1;44834 -1;44917 -1;44991 -1;41556 -2;45220 -2;45430 -2;45512 -2;42921 -1;45760 -1;45942 -1;46026 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12945 B15168.0;22934 B15168.63;23821 B15168.62;31363 B15168.64;32932 B15168.4;29231 B15168.35;33485 B15168.36;38939 B15168.7;39563 B15168.8;29231 B15168.51;33485 B15168.52;38939 B15168.11;39563 B15168.12;36010 B15168.39;39973 B15168.40;44329 B15168.15;44436 B15168.16;38450 B15168.59;44834 B15168.60;44917 B15168.19;44991 B15168.20;41556 B15168.68;45220 B15168.44;45430 B15168.23;45512 B15168.24;41556 B15168.55;45220 B15168.56;45430 B15168.27;45512 B15168.28;42921 B15168.47;45760 B15168.48;45942 B15168.31;46026 B15168.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15200
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15216

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12941 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1867363) 67108864, degreeTerms% "12941 1;12944 -1;24359 -1;25504 -1;31363 -1;32932 -1;32704 -2;35366 -2;38939 -2;39563 -2;43943 -1;44068 -1;44329 -1;44436 -1;32879 -1;35503 -1;44917 -1;44991 -1;41242 -2;41661 -2;45430 -2;45512 -2;45803 -1;45870 -1;45942 -1;46026 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12944 B15168.0;24359 B15168.1;25504 B15168.2;31363 B15168.64;32932 B15168.4;32704 B15168.5;35366 B15168.6;38939 B15168.7;39563 B15168.8;32704 B15168.9;35366 B15168.10;38939 B15168.11;39563 B15168.12;43943 B15168.13;44068 B15168.14;44329 B15168.15;44436 B15168.16;32879 B15168.17;35503 B15168.18;44917 B15168.19;44991 B15168.20;41242 B15168.21;41661 B15168.22;45430 B15168.23;45512 B15168.24;41242 B15168.25;41661 B15168.26;45430 B15168.27;45512 B15168.28;45803 B15168.29;45870 B15168.30;45942 B15168.31;46026 B15168.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12941 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (274497) 67108864, degreeTerms% "12941 1;12943 -1;25912 -1;28624 -1;29231 -1;33485 -1;32704 -1;35366 -1;38939 -1;39563 -1;33157 -1;38424 -1;36010 -1;39973 -1;43943 -1;44068 -1;44329 -1;44436 -1;37289 -1;41013 -1;41556 -1;45220 -1;41242 -1;41661 -1;45430 -1;45512 -1;42081 -1;45659 -1;42921 -1;45760 -1;45803 -1;45870 -1;45942 -1;46026 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12943 B15168.74;25912 B15168.33;28624 B15168.34;29231 B15168.35;33485 B15168.36;32704 B15168.5;35366 B15168.6;38939 B15168.7;39563 B15168.8;33157 B15168.37;38424 B15168.38;36010 B15168.39;39973 B15168.40;43943 B15168.13;44068 B15168.14;44329 B15168.15;44436 B15168.16;37289 B15168.41;41013 B15168.42;41556 B15168.68;45220 B15168.44;41242 B15168.21;41661 B15168.22;45430 B15168.23;45512 B15168.24;42081 B15168.45;45659 B15168.46;42921 B15168.47;45760 B15168.48;45803 B15168.29;45870 B15168.30;45942 B15168.31;46026 B15168.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (274497) 67108864, degreeTerms% "12941 1;12943 -1;25912 -1;28624 -1;29231 -1;33485 -1;32704 -1;35366 -1;38939 -1;39563 -1;33157 -1;38424 -1;36010 -1;39973 -1;43943 -1;44068 -1;44329 -1;44436 -1;37289 -1;41013 -1;41556 -1;45220 -1;41242 -1;41661 -1;45430 -1;45512 -1;42081 -1;45659 -1;42921 -1;45760 -1;45803 -1;45870 -1;45942 -1;46026 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12941 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-103487) 8388608, degreeTerms% "12941 1;12942 -1;30418 -1;32374 -1;38450 -1;44834 -1;32879 -1;35503 -1;44917 -1;44991 -1;37289 -2;41013 -2;41556 -2;45220 -2;41242 -2;41661 -2;45430 -2;45512 -2;42081 -1;45659 -1;42921 -1;45760 -1;45803 -1;45870 -1;45942 -1;46026 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12942 B15168.0;30418 B15168.57;32374 B15168.58;38450 B15168.59;44834 B15168.60;32879 B15168.17;35503 B15168.18;44917 B15168.19;44991 B15168.20;37289 B15168.41;41013 B15168.42;41556 B15168.68;45220 B15168.44;41242 B15168.21;41661 B15168.22;45430 B15168.23;45512 B15168.24;37289 B15168.53;41013 B15168.54;41556 B15168.55;45220 B15168.56;41242 B15168.25;41661 B15168.26;45430 B15168.27;45512 B15168.28;42081 B15168.45;45659 B15168.46;42921 B15168.47;45760 B15168.48;45803 B15168.29;45870 B15168.30;45942 B15168.31;46026 B15168.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12947 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (305697) 8388608, degreeTerms% "12947 1;12953 -1;22378 -1;23823 -1;25502 -1;32933 -1;28620 -1;33486 -1;35362 -1;39564 -1;28625 -1;33489 -1;35364 -1;39566 -1;38426 -1;39994 -1;44069 -1;44439 -1;32376 -1;44838 -1;35501 -1;44987 -1;41008 -1;45223 -1;41654 -1;45513 -1;41012 -1;45225 -1;41657 -1;45514 -1;45660 -1;45761 -1;45871 -1;46027 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12953 B15168.0;22378 B15168.61;23823 B15168.62;25502 B15168.2;32933 B15168.4;28620 B15168.34;33486 B15168.36;35362 B15168.6;39564 B15168.8;28625 B15168.50;33489 B15168.52;35364 B15168.10;39566 B15168.12;38426 B15168.38;39994 B15168.40;44069 B15168.14;44439 B15168.16;32376 B15168.58;44838 B15168.60;35501 B15168.18;44987 B15168.20;41008 B15168.42;45223 B15168.44;41654 B15168.22;45513 B15168.24;41012 B15168.54;45225 B15168.56;41657 B15168.26;45514 B15168.28;45660 B15168.46;45761 B15168.48;45871 B15168.30;46027 B15168.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12947 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (257969) 33554432, degreeTerms% "12947 1;12952 -1;22950 -1;23823 -1;31370 -1;32933 -1;29257 -1;33486 -1;38940 -1;39564 -1;29267 -1;33489 -1;38942 -1;39566 -1;36031 -1;39994 -1;44331 -1;44439 -1;38480 -1;44838 -1;44899 -1;44987 -1;41572 -1;45223 -1;45422 -1;45513 -1;41585 -1;45225 -1;45425 -1;45514 -1;42950 -1;45761 -1;45943 -1;46027 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12952 B15168.0;22950 B15168.63;23823 B15168.62;31370 B15168.64;32933 B15168.4;29257 B15168.35;33486 B15168.36;38940 B15168.7;39564 B15168.8;29267 B15168.51;33489 B15168.52;38942 B15168.11;39566 B15168.12;36031 B15168.39;39994 B15168.40;44331 B15168.15;44439 B15168.16;38480 B15168.59;44838 B15168.60;44899 B15168.77;44987 B15168.20;41572 B15168.43;45223 B15168.44;45422 B15168.23;45513 B15168.24;41585 B15168.70;45225 B15168.56;45425 B15168.27;45514 B15168.28;42950 B15168.47;45761 B15168.48;45943 B15168.31;46027 B15168.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12947 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (92189) 16777216, degreeTerms% "12947 1;12951 -1;24339 -1;25502 -1;31370 -1;32933 -1;32650 -1;35362 -1;38940 -1;39564 -1;32669 -1;35364 -1;38942 -1;39566 -1;43944 -1;44069 -1;44331 -1;44439 -1;32856 -1;35501 -1;44899 -1;44987 -1;41191 -1;41654 -1;45422 -1;45513 -1;41221 -1;41657 -1;45425 -1;45514 -1;45784 -1;45871 -1;45943 -1;46027 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12951 B15168.0;24339 B15168.1;25502 B15168.2;31370 B15168.64;32933 B15168.4;32650 B15168.5;35362 B15168.6;38940 B15168.7;39564 B15168.8;32669 B15168.9;35364 B15168.10;38942 B15168.11;39566 B15168.12;43944 B15168.13;44069 B15168.14;44331 B15168.15;44439 B15168.16;32856 B15168.17;35501 B15168.18;44899 B15168.77;44987 B15168.20;41191 B15168.21;41654 B15168.22;45422 B15168.23;45513 B15168.24;41221 B15168.25;41657 B15168.26;45425 B15168.27;45514 B15168.28;45784 B15168.29;45871 B15168.30;45943 B15168.31;46027 B15168.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12947 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-17325) 1048576, degreeTerms% "12947 1;12950 -1;25880 -1;28620 -1;29257 -1;33486 -1;32650 -1;35362 -1;38940 -1;39564 -1;33144 -1;38426 -1;36031 -1;39994 -1;43944 -1;44069 -1;44331 -1;44439 -1;37264 -1;41008 -1;41572 -1;45223 -1;41191 -1;41654 -1;45422 -1;45513 -1;42076 -1;45660 -1;42950 -1;45761 -1;45784 -1;45871 -1;45943 -1;46027 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12950 B15168.0;25880 B15168.33;28620 B15168.34;29257 B15168.35;33486 B15168.36;32650 B15168.5;35362 B15168.6;38940 B15168.7;39564 B15168.8;33144 B15168.37;38426 B15168.38;36031 B15168.39;39994 B15168.40;43944 B15168.13;44069 B15168.14;44331 B15168.15;44439 B15168.16;37264 B15168.41;41008 B15168.42;41572 B15168.43;45223 B15168.44;41191 B15168.21;41654 B15168.22;45422 B15168.23;45513 B15168.24;42076 B15168.45;45660 B15168.46;42950 B15168.47;45761 B15168.48;45784 B15168.29;45871 B15168.30;45943 B15168.31;46027 B15168.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12947 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (44959) 67108864, degreeTerms% "12947 1;12949 -1;25913 -1;28625 -1;29267 -1;33489 -1;32669 -1;35364 -1;38942 -1;39566 -1;33144 -1;38426 -1;36031 -1;39994 -1;43944 -1;44069 -1;44331 -1;44439 -1;37294 -1;41012 -1;41585 -1;45225 -1;41221 -1;41657 -1;45425 -1;45514 -1;42076 -1;45660 -1;42950 -1;45761 -1;45784 -1;45871 -1;45943 -1;46027 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12949 B15168.0;25913 B15168.49;28625 B15168.50;29267 B15168.51;33489 B15168.52;32669 B15168.9;35364 B15168.10;38942 B15168.11;39566 B15168.12;33144 B15168.37;38426 B15168.38;36031 B15168.39;39994 B15168.40;43944 B15168.13;44069 B15168.14;44331 B15168.15;44439 B15168.16;37294 B15168.53;41012 B15168.54;41585 B15168.70;45225 B15168.56;41221 B15168.25;41657 B15168.26;45425 B15168.27;45514 B15168.28;42076 B15168.45;45660 B15168.46;42950 B15168.47;45761 B15168.48;45784 B15168.29;45871 B15168.30;45943 B15168.31;46027 B15168.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12947 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (29855) 67108864, degreeTerms% "12947 1;12948 -1;30422 -1;32376 -1;38480 -1;44838 -1;32856 -1;35501 -1;44899 -1;44987 -1;37264 -1;41008 -1;41572 -1;45223 -1;41191 -1;41654 -1;45422 -1;45513 -1;37294 -1;41012 -1;41585 -1;45225 -1;41221 -1;41657 -1;45425 -1;45514 -1;42076 -1;45660 -1;42950 -1;45761 -1;45784 -1;45871 -1;45943 -1;46027 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12948 B15168.0;30422 B15168.57;32376 B15168.58;38480 B15168.59;44838 B15168.60;32856 B15168.17;35501 B15168.18;44899 B15168.77;44987 B15168.20;37264 B15168.41;41008 B15168.42;41572 B15168.43;45223 B15168.44;41191 B15168.21;41654 B15168.22;45422 B15168.23;45513 B15168.24;37294 B15168.53;41012 B15168.54;41585 B15168.70;45225 B15168.56;41221 B15168.25;41657 B15168.26;45425 B15168.27;45514 B15168.28;42076 B15168.45;45660 B15168.46;42950 B15168.47;45761 B15168.48;45784 B15168.29;45871 B15168.30;45943 B15168.31;46027 B15168.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12954 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-565655) 67108864, degreeTerms% "12954 1;12959 -1;22379 -1;23824 -1;25505 -1;32935 -1;28621 -2;33487 -2;35365 -2;39568 -2;38425 -1;39992 -1;44070 -1;44440 -1;32378 -1;44839 -1;35504 -1;44989 -1;41010 -2;45224 -2;41659 -2;45515 -2;45661 -1;45762 -1;45872 -1;46028 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12959 B15168.0;22379 B15168.61;23824 B15168.62;25505 B15168.2;32935 B15168.4;28621 B15168.34;33487 B15168.36;35365 B15168.6;39568 B15168.8;28621 B15168.50;33487 B15168.52;35365 B15168.10;39568 B15168.12;38425 B15168.38;39992 B15168.40;44070 B15168.14;44440 B15168.16;32378 B15168.58;44839 B15168.60;35504 B15168.18;44989 B15168.20;41010 B15168.42;45224 B15168.44;41659 B15168.22;45515 B15168.24;41010 B15168.54;45224 B15168.56;41659 B15168.26;45515 B15168.28;45661 B15168.46;45762 B15168.48;45872 B15168.30;46028 B15168.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12954 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-378867) 67108864, degreeTerms% "12954 1;12958 -1;22949 -1;23824 -1;31374 -1;32935 -1;29252 -2;33487 -2;38944 -2;39568 -2;36021 -1;39992 -1;44332 -1;44440 -1;38478 -1;44839 -1;44915 -1;44989 -1;41554 -2;45224 -2;45427 -2;45515 -2;42939 -1;45762 -1;45944 -1;46028 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12958 B15168.0;22949 B15168.63;23824 B15168.62;31374 B15168.3;32935 B15168.4;29252 B15168.35;33487 B15168.36;38944 B15168.7;39568 B15168.8;29252 B15168.51;33487 B15168.52;38944 B15168.11;39568 B15168.12;36021 B15168.39;39992 B15168.40;44332 B15168.15;44440 B15168.16;38478 B15168.59;44839 B15168.60;44915 B15168.19;44989 B15168.20;41554 B15168.43;45224 B15168.44;45427 B15168.23;45515 B15168.24;41554 B15168.70;45224 B15168.56;45427 B15168.27;45515 B15168.28;42939 B15168.47;45762 B15168.48;45944 B15168.31;46028 B15168.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12954 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-806745) 33554432, degreeTerms% "12954 1;12957 -1;24360 -1;25505 -1;31374 -1;32935 -1;32690 -2;35365 -2;38944 -2;39568 -2;43946 -1;44070 -1;44332 -1;44440 -1;32883 -1;35504 -1;44915 -1;44989 -1;41240 -2;41659 -2;45427 -2;45515 -2;45804 -1;45872 -1;45944 -1;46028 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12957 B15168.0;24360 B15168.1;25505 B15168.2;31374 B15168.3;32935 B15168.4;32690 B15168.5;35365 B15168.6;38944 B15168.7;39568 B15168.8;32690 B15168.9;35365 B15168.10;38944 B15168.11;39568 B15168.12;43946 B15168.13;44070 B15168.14;44332 B15168.15;44440 B15168.16;32883 B15168.17;35504 B15168.18;44915 B15168.19;44989 B15168.20;41240 B15168.21;41659 B15168.22;45427 B15168.23;45515 B15168.24;41240 B15168.25;41659 B15168.26;45427 B15168.27;45515 B15168.28;45804 B15168.29;45872 B15168.30;45944 B15168.31;46028 B15168.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12954 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (297587) 67108864, degreeTerms% "12954 1;12956 -1;25888 -1;28621 -1;29252 -1;33487 -1;32690 -1;35365 -1;38944 -1;39568 -1;33126 -1;38425 -1;36021 -1;39992 -1;43946 -1;44070 -1;44332 -1;44440 -1;37273 -1;41010 -1;41554 -1;45224 -1;41240 -1;41659 -1;45427 -1;45515 -1;42062 -1;45661 -1;42939 -1;45762 -1;45804 -1;45872 -1;45944 -1;46028 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12956 B15168.74;25888 B15168.33;28621 B15168.34;29252 B15168.35;33487 B15168.36;32690 B15168.5;35365 B15168.6;38944 B15168.7;39568 B15168.8;33126 B15168.37;38425 B15168.38;36021 B15168.39;39992 B15168.40;43946 B15168.13;44070 B15168.14;44332 B15168.15;44440 B15168.16;37273 B15168.41;41010 B15168.42;41554 B15168.43;45224 B15168.44;41240 B15168.21;41659 B15168.22;45427 B15168.23;45515 B15168.24;42062 B15168.45;45661 B15168.46;42939 B15168.47;45762 B15168.48;45804 B15168.29;45872 B15168.30;45944 B15168.31;46028 B15168.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (297587) 67108864, degreeTerms% "12954 1;12956 -1;25888 -1;28621 -1;29252 -1;33487 -1;32690 -1;35365 -1;38944 -1;39568 -1;33126 -1;38425 -1;36021 -1;39992 -1;43946 -1;44070 -1;44332 -1;44440 -1;37273 -1;41010 -1;41554 -1;45224 -1;41240 -1;41659 -1;45427 -1;45515 -1;42062 -1;45661 -1;42939 -1;45762 -1;45804 -1;45872 -1;45944 -1;46028 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12954 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (53693) 67108864, degreeTerms% "12954 1;12955 -1;30424 -1;32378 -1;38478 -1;44839 -1;32883 -1;35504 -1;44915 -1;44989 -1;37273 -2;41010 -2;41554 -2;45224 -2;41240 -2;41659 -2;45427 -2;45515 -2;42062 -1;45661 -1;42939 -1;45762 -1;45804 -1;45872 -1;45944 -1;46028 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12955 B15168.0;30424 B15168.57;32378 B15168.58;38478 B15168.59;44839 B15168.60;32883 B15168.17;35504 B15168.18;44915 B15168.19;44989 B15168.20;37273 B15168.41;41010 B15168.42;41554 B15168.43;45224 B15168.44;41240 B15168.21;41659 B15168.22;45427 B15168.23;45515 B15168.24;37273 B15168.53;41010 B15168.54;41554 B15168.70;45224 B15168.56;41240 B15168.25;41659 B15168.26;45427 B15168.27;45515 B15168.28;42062 B15168.45;45661 B15168.46;42939 B15168.47;45762 B15168.48;45804 B15168.29;45872 B15168.30;45944 B15168.31;46028 B15168.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15216
end
