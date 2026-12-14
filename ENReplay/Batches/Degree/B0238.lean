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
namespace EN.Certificate.ReplayDegreeRows.Rows15232

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12960 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1638629) 67108864, degreeTerms% "12960 1;12965 -1;22385 -1;23825 -1;25512 -1;32936 -1;28648 -2;33490 -2;35381 -2;39569 -2;38428 -1;39962 -1;44071 -1;44448 -1;32415 -1;44854 -1;35526 -1;44998 -1;41060 -2;45234 -2;41707 -2;45546 -2;45675 -1;45763 -1;45873 -1;46029 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12965 B15168.0;22385 B15168.61;23825 B15168.62;25512 B15168.2;32936 B15168.4;28648 B15168.34;33490 B15168.36;35381 B15168.6;39569 B15168.8;28648 B15168.50;33490 B15168.52;35381 B15168.10;39569 B15168.12;38428 B15168.38;39962 B15168.40;44071 B15168.14;44448 B15168.16;32415 B15168.58;44854 B15168.60;35526 B15168.18;44998 B15168.20;41060 B15168.42;45234 B15168.44;41707 B15168.22;45546 B15168.24;41060 B15168.54;45234 B15168.56;41707 B15168.26;45546 B15168.28;45675 B15168.46;45763 B15168.48;45873 B15168.30;46029 B15168.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12960 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1305021) 67108864, degreeTerms% "12960 1;12964 -1;22924 -1;23825 -1;31349 -1;32936 -1;29214 -2;33490 -2;38918 -2;39569 -2;36011 -1;39962 -1;44319 -1;44448 -1;38463 -1;44854 -1;44905 -1;44998 -1;41576 -2;45234 -2;45444 -2;45546 -2;42931 -1;45763 -1;45945 -1;46029 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12964 B15168.0;22924 B15168.63;23825 B15168.62;31349 B15168.64;32936 B15168.4;29214 B15168.35;33490 B15168.36;38918 B15168.75;39569 B15168.8;29214 B15168.51;33490 B15168.52;38918 B15168.65;39569 B15168.12;36011 B15168.39;39962 B15168.40;44319 B15168.76;44448 B15168.16;38463 B15168.59;44854 B15168.60;44905 B15168.77;44998 B15168.20;41576 B15168.68;45234 B15168.44;45444 B15168.23;45546 B15168.24;41576 B15168.55;45234 B15168.56;45444 B15168.27;45546 B15168.28;42931 B15168.47;45763 B15168.48;45945 B15168.31;46029 B15168.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12960 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1120167) 67108864, degreeTerms% "12960 1;12963 -1;24325 -1;25512 -1;31349 -1;32936 -1;32653 -2;35381 -2;38918 -2;39569 -2;43948 -1;44071 -1;44319 -1;44448 -1;32863 -1;35526 -1;44905 -1;44998 -1;41209 -2;41707 -2;45444 -2;45546 -2;45793 -1;45873 -1;45945 -1;46029 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12963 B15168.0;24325 B15168.1;25512 B15168.2;31349 B15168.64;32936 B15168.4;32653 B15168.5;35381 B15168.6;38918 B15168.75;39569 B15168.8;32653 B15168.9;35381 B15168.10;38918 B15168.65;39569 B15168.12;43948 B15168.13;44071 B15168.14;44319 B15168.76;44448 B15168.16;32863 B15168.17;35526 B15168.18;44905 B15168.77;44998 B15168.20;41209 B15168.21;41707 B15168.22;45444 B15168.23;45546 B15168.24;41209 B15168.25;41707 B15168.26;45444 B15168.27;45546 B15168.28;45793 B15168.29;45873 B15168.30;45945 B15168.31;46029 B15168.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12960 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-518337) 67108864, degreeTerms% "12960 1;12962 -1;25914 -1;28648 -1;29214 -1;33490 -1;32653 -1;35381 -1;38918 -1;39569 -1;33158 -1;38428 -1;36011 -1;39962 -1;43948 -1;44071 -1;44319 -1;44448 -1;37313 -1;41060 -1;41576 -1;45234 -1;41209 -1;41707 -1;45444 -1;45546 -1;42087 -1;45675 -1;42931 -1;45763 -1;45793 -1;45873 -1;45945 -1;46029 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12962 B15168.74;25914 B15168.33;28648 B15168.34;29214 B15168.35;33490 B15168.36;32653 B15168.5;35381 B15168.6;38918 B15168.75;39569 B15168.8;33158 B15168.37;38428 B15168.38;36011 B15168.39;39962 B15168.40;43948 B15168.13;44071 B15168.14;44319 B15168.76;44448 B15168.16;37313 B15168.41;41060 B15168.42;41576 B15168.68;45234 B15168.44;41209 B15168.21;41707 B15168.22;45444 B15168.23;45546 B15168.24;42087 B15168.67;45675 B15168.46;42931 B15168.47;45763 B15168.48;45793 B15168.29;45873 B15168.30;45945 B15168.31;46029 B15168.32"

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

noncomputable def row4 : WeightedRow := ⟨mkRat (-518337) 67108864, degreeTerms% "12960 1;12962 -1;25914 -1;28648 -1;29214 -1;33490 -1;32653 -1;35381 -1;38918 -1;39569 -1;33158 -1;38428 -1;36011 -1;39962 -1;43948 -1;44071 -1;44319 -1;44448 -1;37313 -1;41060 -1;41576 -1;45234 -1;41209 -1;41707 -1;45444 -1;45546 -1;42087 -1;45675 -1;42931 -1;45763 -1;45793 -1;45873 -1;45945 -1;46029 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12960 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-685265) 67108864, degreeTerms% "12960 1;12961 -1;30453 -1;32415 -1;38463 -1;44854 -1;32863 -1;35526 -1;44905 -1;44998 -1;37313 -2;41060 -2;41576 -2;45234 -2;41209 -2;41707 -2;45444 -2;45546 -2;42087 -1;45675 -1;42931 -1;45763 -1;45793 -1;45873 -1;45945 -1;46029 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12961 B15168.0;30453 B15168.57;32415 B15168.58;38463 B15168.59;44854 B15168.60;32863 B15168.17;35526 B15168.18;44905 B15168.77;44998 B15168.20;37313 B15168.41;41060 B15168.42;41576 B15168.68;45234 B15168.44;41209 B15168.21;41707 B15168.22;45444 B15168.23;45546 B15168.24;37313 B15168.53;41060 B15168.54;41576 B15168.55;45234 B15168.56;41209 B15168.25;41707 B15168.26;45444 B15168.27;45546 B15168.28;42087 B15168.67;45675 B15168.46;42931 B15168.47;45763 B15168.48;45793 B15168.29;45873 B15168.30;45945 B15168.31;46029 B15168.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12966 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1080421) 67108864, degreeTerms% "12966 1;12971 -1;22386 -1;23826 -1;25515 -1;32938 -1;28649 -2;33492 -2;35384 -2;39571 -2;38429 -1;39963 -1;44072 -1;44449 -1;32405 -1;44849 -1;35528 -1;45002 -1;41062 -2;45235 -2;41712 -2;45547 -2;45676 -1;45764 -1;45874 -1;46030 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12971 B15168.0;22386 B15168.61;23826 B15168.62;25515 B15168.2;32938 B15168.4;28649 B15168.34;33492 B15168.36;35384 B15168.6;39571 B15168.8;28649 B15168.50;33492 B15168.52;35384 B15168.10;39571 B15168.12;38429 B15168.38;39963 B15168.40;44072 B15168.14;44449 B15168.16;32405 B15168.58;44849 B15168.60;35528 B15168.18;45002 B15168.20;41062 B15168.42;45235 B15168.44;41712 B15168.22;45547 B15168.24;41062 B15168.54;45235 B15168.56;41712 B15168.26;45547 B15168.28;45676 B15168.46;45764 B15168.48;45874 B15168.30;46030 B15168.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12966 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-106477) 16777216, degreeTerms% "12966 1;12970 -1;22925 -1;23826 -1;31351 -1;32938 -1;29215 -2;33492 -2;38920 -2;39571 -2;36006 -1;39963 -1;44321 -1;44449 -1;38448 -1;44849 -1;44910 -1;45002 -1;41549 -2;45235 -2;45449 -2;45547 -2;42917 -1;45764 -1;45946 -1;46030 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12970 B15168.0;22925 B15168.63;23826 B15168.62;31351 B15168.64;32938 B15168.4;29215 B15168.35;33492 B15168.36;38920 B15168.75;39571 B15168.8;29215 B15168.51;33492 B15168.52;38920 B15168.65;39571 B15168.12;36006 B15168.39;39963 B15168.40;44321 B15168.76;44449 B15168.16;38448 B15168.59;44849 B15168.60;44910 B15168.77;45002 B15168.20;41549 B15168.68;45235 B15168.44;45449 B15168.23;45547 B15168.24;41549 B15168.55;45235 B15168.56;45449 B15168.27;45547 B15168.28;42917 B15168.47;45764 B15168.48;45946 B15168.31;46030 B15168.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12966 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2586435) 67108864, degreeTerms% "12966 1;12969 -1;24331 -1;25515 -1;31351 -1;32938 -1;32662 -2;35384 -2;38920 -2;39571 -2;43949 -1;44072 -1;44321 -1;44449 -1;32866 -1;35528 -1;44910 -1;45002 -1;41218 -2;41712 -2;45449 -2;45547 -2;45798 -1;45874 -1;45946 -1;46030 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12969 B15168.0;24331 B15168.1;25515 B15168.2;31351 B15168.64;32938 B15168.4;32662 B15168.5;35384 B15168.6;38920 B15168.75;39571 B15168.8;32662 B15168.9;35384 B15168.10;38920 B15168.65;39571 B15168.12;43949 B15168.13;44072 B15168.14;44321 B15168.76;44449 B15168.16;32866 B15168.17;35528 B15168.18;44910 B15168.77;45002 B15168.20;41218 B15168.21;41712 B15168.22;45449 B15168.23;45547 B15168.24;41218 B15168.25;41712 B15168.26;45449 B15168.27;45547 B15168.28;45798 B15168.29;45874 B15168.30;45946 B15168.31;46030 B15168.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12966 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-989737) 67108864, degreeTerms% "12966 1;12968 -1;25915 -1;28649 -1;29215 -1;33492 -1;32662 -1;35384 -1;38920 -1;39571 -1;33156 -1;38429 -1;36006 -1;39963 -1;43949 -1;44072 -1;44321 -1;44449 -1;37299 -1;41062 -1;41549 -1;45235 -1;41218 -1;41712 -1;45449 -1;45547 -1;42082 -1;45676 -1;42917 -1;45764 -1;45798 -1;45874 -1;45946 -1;46030 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12968 B15168.74;25915 B15168.33;28649 B15168.34;29215 B15168.35;33492 B15168.36;32662 B15168.5;35384 B15168.6;38920 B15168.75;39571 B15168.8;33156 B15168.37;38429 B15168.38;36006 B15168.39;39963 B15168.40;43949 B15168.13;44072 B15168.14;44321 B15168.76;44449 B15168.16;37299 B15168.41;41062 B15168.42;41549 B15168.68;45235 B15168.44;41218 B15168.21;41712 B15168.22;45449 B15168.23;45547 B15168.24;42082 B15168.67;45676 B15168.46;42917 B15168.47;45764 B15168.48;45798 B15168.29;45874 B15168.30;45946 B15168.31;46030 B15168.32"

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

noncomputable def row10 : WeightedRow := ⟨mkRat (-989737) 67108864, degreeTerms% "12966 1;12968 -1;25915 -1;28649 -1;29215 -1;33492 -1;32662 -1;35384 -1;38920 -1;39571 -1;33156 -1;38429 -1;36006 -1;39963 -1;43949 -1;44072 -1;44321 -1;44449 -1;37299 -1;41062 -1;41549 -1;45235 -1;41218 -1;41712 -1;45449 -1;45547 -1;42082 -1;45676 -1;42917 -1;45764 -1;45798 -1;45874 -1;45946 -1;46030 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12966 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-102049) 33554432, degreeTerms% "12966 1;12967 -1;30430 -1;32405 -1;38448 -1;44849 -1;32866 -1;35528 -1;44910 -1;45002 -1;37299 -2;41062 -2;41549 -2;45235 -2;41218 -2;41712 -2;45449 -2;45547 -2;42082 -1;45676 -1;42917 -1;45764 -1;45798 -1;45874 -1;45946 -1;46030 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12967 B15168.0;30430 B15168.57;32405 B15168.58;38448 B15168.59;44849 B15168.60;32866 B15168.17;35528 B15168.18;44910 B15168.77;45002 B15168.20;37299 B15168.41;41062 B15168.42;41549 B15168.68;45235 B15168.44;41218 B15168.21;41712 B15168.22;45449 B15168.23;45547 B15168.24;37299 B15168.53;41062 B15168.54;41549 B15168.55;45235 B15168.56;41218 B15168.25;41712 B15168.26;45449 B15168.27;45547 B15168.28;42082 B15168.67;45676 B15168.46;42917 B15168.47;45764 B15168.48;45798 B15168.29;45874 B15168.30;45946 B15168.31;46030 B15168.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12972 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-783257) 67108864, degreeTerms% "12972 1;12978 -1;22387 -1;23827 -1;25513 -1;32939 -1;28636 -1;33493 -1;35377 -1;39572 -1;28650 -1;33496 -1;35382 -1;39574 -1;38431 -1;39969 -1;44073 -1;44452 -1;32413 -1;44856 -1;35523 -1;44993 -1;41045 -1;45238 -1;41694 -1;45548 -1;41061 -1;45240 -1;41708 -1;45549 -1;45677 -1;45765 -1;45875 -1;46031 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12978 B15168.0;22387 B15168.61;23827 B15168.62;25513 B15168.2;32939 B15168.4;28636 B15168.34;33493 B15168.36;35377 B15168.6;39572 B15168.8;28650 B15168.50;33496 B15168.52;35382 B15168.10;39574 B15168.12;38431 B15168.38;39969 B15168.40;44073 B15168.14;44452 B15168.16;32413 B15168.58;44856 B15168.60;35523 B15168.18;44993 B15168.20;41045 B15168.42;45238 B15168.44;41694 B15168.22;45548 B15168.24;41061 B15168.54;45240 B15168.56;41708 B15168.26;45549 B15168.28;45677 B15168.46;45765 B15168.48;45875 B15168.30;46031 B15168.32"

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
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12972 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-568215) 67108864, degreeTerms% "12972 1;12977 -1;22930 -1;23827 -1;31353 -1;32939 -1;29219 -1;33493 -1;38924 -1;39572 -1;29223 -1;33496 -1;38927 -1;39574 -1;36015 -1;39969 -1;44325 -1;44452 -1;38469 -1;44856 -1;44894 -1;44993 -1;41570 -1;45238 -1;45433 -1;45548 -1;41579 -1;45240 -1;45445 -1;45549 -1;42934 -1;45765 -1;45947 -1;46031 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12977 B15168.0;22930 B15168.63;23827 B15168.62;31353 B15168.64;32939 B15168.4;29219 B15168.35;33493 B15168.36;38924 B15168.75;39572 B15168.8;29223 B15168.51;33496 B15168.52;38927 B15168.65;39574 B15168.12;36015 B15168.39;39969 B15168.40;44325 B15168.76;44452 B15168.16;38469 B15168.59;44856 B15168.60;44894 B15168.77;44993 B15168.20;41570 B15168.43;45238 B15168.44;45433 B15168.23;45548 B15168.24;41579 B15168.55;45240 B15168.56;45445 B15168.27;45549 B15168.28;42934 B15168.47;45765 B15168.48;45947 B15168.31;46031 B15168.32"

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
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12972 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-646141) 67108864, degreeTerms% "12972 1;12976 -1;24326 -1;25513 -1;31353 -1;32939 -1;32643 -1;35377 -1;38924 -1;39572 -1;32654 -1;35382 -1;38927 -1;39574 -1;43950 -1;44073 -1;44325 -1;44452 -1;32854 -1;35523 -1;44894 -1;44993 -1;41188 -1;41694 -1;45433 -1;45548 -1;41210 -1;41708 -1;45445 -1;45549 -1;45783 -1;45875 -1;45947 -1;46031 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12976 B15168.0;24326 B15168.1;25513 B15168.2;31353 B15168.64;32939 B15168.4;32643 B15168.5;35377 B15168.6;38924 B15168.75;39572 B15168.8;32654 B15168.9;35382 B15168.10;38927 B15168.65;39574 B15168.12;43950 B15168.13;44073 B15168.14;44325 B15168.76;44452 B15168.16;32854 B15168.17;35523 B15168.18;44894 B15168.77;44993 B15168.20;41188 B15168.21;41694 B15168.22;45433 B15168.23;45548 B15168.24;41210 B15168.25;41708 B15168.26;45445 B15168.27;45549 B15168.28;45783 B15168.29;45875 B15168.30;45947 B15168.31;46031 B15168.32"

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
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12972 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-80871) 16777216, degreeTerms% "12972 1;12975 -1;25881 -1;28636 -1;29219 -1;33493 -1;32643 -1;35377 -1;38924 -1;39572 -1;33143 -1;38431 -1;36015 -1;39969 -1;43950 -1;44073 -1;44325 -1;44452 -1;37269 -1;41045 -1;41570 -1;45238 -1;41188 -1;41694 -1;45433 -1;45548 -1;42079 -1;45677 -1;42934 -1;45765 -1;45783 -1;45875 -1;45947 -1;46031 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12975 B15168.0;25881 B15168.33;28636 B15168.34;29219 B15168.35;33493 B15168.36;32643 B15168.5;35377 B15168.6;38924 B15168.75;39572 B15168.8;33143 B15168.37;38431 B15168.38;36015 B15168.39;39969 B15168.40;43950 B15168.13;44073 B15168.14;44325 B15168.76;44452 B15168.16;37269 B15168.41;41045 B15168.42;41570 B15168.43;45238 B15168.44;41188 B15168.21;41694 B15168.22;45433 B15168.23;45548 B15168.24;42079 B15168.45;45677 B15168.46;42934 B15168.47;45765 B15168.48;45783 B15168.29;45875 B15168.30;45947 B15168.31;46031 B15168.32"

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

end EN.Certificate.ReplayDegreeRows.Rows15232
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15248

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12972 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1021679) 67108864, degreeTerms% "12972 1;12974 -1;25916 -1;28650 -1;29223 -1;33496 -1;32654 -1;35382 -1;38927 -1;39574 -1;33143 -1;38431 -1;36015 -1;39969 -1;43950 -1;44073 -1;44325 -1;44452 -1;37314 -1;41061 -1;41579 -1;45240 -1;41210 -1;41708 -1;45445 -1;45549 -1;42079 -1;45677 -1;42934 -1;45765 -1;45783 -1;45875 -1;45947 -1;46031 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12974 B15168.0;25916 B15168.49;28650 B15168.50;29223 B15168.51;33496 B15168.52;32654 B15168.9;35382 B15168.10;38927 B15168.65;39574 B15168.12;33143 B15168.37;38431 B15168.38;36015 B15168.39;39969 B15168.40;43950 B15168.13;44073 B15168.14;44325 B15168.76;44452 B15168.16;37314 B15168.53;41061 B15168.54;41579 B15168.55;45240 B15168.56;41210 B15168.25;41708 B15168.26;45445 B15168.27;45549 B15168.28;42079 B15168.45;45677 B15168.46;42934 B15168.47;45765 B15168.48;45783 B15168.29;45875 B15168.30;45947 B15168.31;46031 B15168.32"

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
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12972 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-659603) 67108864, degreeTerms% "12972 1;12973 -1;30451 -1;32413 -1;38469 -1;44856 -1;32854 -1;35523 -1;44894 -1;44993 -1;37269 -1;41045 -1;41570 -1;45238 -1;41188 -1;41694 -1;45433 -1;45548 -1;37314 -1;41061 -1;41579 -1;45240 -1;41210 -1;41708 -1;45445 -1;45549 -1;42079 -1;45677 -1;42934 -1;45765 -1;45783 -1;45875 -1;45947 -1;46031 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12973 B15168.0;30451 B15168.57;32413 B15168.58;38469 B15168.59;44856 B15168.60;32854 B15168.17;35523 B15168.18;44894 B15168.77;44993 B15168.20;37269 B15168.41;41045 B15168.42;41570 B15168.43;45238 B15168.44;41188 B15168.21;41694 B15168.22;45433 B15168.23;45548 B15168.24;37314 B15168.53;41061 B15168.54;41579 B15168.55;45240 B15168.56;41210 B15168.25;41708 B15168.26;45445 B15168.27;45549 B15168.28;42079 B15168.45;45677 B15168.46;42934 B15168.47;45765 B15168.48;45783 B15168.29;45875 B15168.30;45947 B15168.31;46031 B15168.32"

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
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12979 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-809695) 67108864, degreeTerms% "12979 1;12984 -1;22388 -1;23828 -1;25516 -1;32941 -1;28641 -2;33494 -2;35383 -2;39576 -2;38430 -1;39967 -1;44074 -1;44453 -1;32416 -1;44857 -1;35530 -1;45000 -1;41056 -2;45239 -2;41710 -2;45550 -2;45678 -1;45766 -1;45876 -1;46032 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12984 B15168.0;22388 B15168.61;23828 B15168.62;25516 B15168.2;32941 B15168.4;28641 B15168.34;33494 B15168.36;35383 B15168.6;39576 B15168.8;28641 B15168.50;33494 B15168.52;35383 B15168.10;39576 B15168.12;38430 B15168.38;39967 B15168.40;44074 B15168.14;44453 B15168.16;32416 B15168.58;44857 B15168.60;35530 B15168.18;45000 B15168.20;41056 B15168.42;45239 B15168.44;41710 B15168.22;45550 B15168.24;41056 B15168.54;45239 B15168.56;41710 B15168.26;45550 B15168.28;45678 B15168.46;45766 B15168.48;45876 B15168.30;46032 B15168.32"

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
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12979 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-42951) 8388608, degreeTerms% "12979 1;12983 -1;22929 -1;23828 -1;31357 -1;32941 -1;29218 -2;33494 -2;38925 -2;39576 -2;36013 -1;39967 -1;44324 -1;44453 -1;38467 -1;44857 -1;44909 -1;45000 -1;41552 -2;45239 -2;45447 -2;45550 -2;42932 -1;45766 -1;45948 -1;46032 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12983 B15168.0;22929 B15168.63;23828 B15168.62;31357 B15168.64;32941 B15168.4;29218 B15168.35;33494 B15168.36;38925 B15168.75;39576 B15168.8;29218 B15168.51;33494 B15168.52;38925 B15168.65;39576 B15168.12;36013 B15168.39;39967 B15168.40;44324 B15168.76;44453 B15168.16;38467 B15168.59;44857 B15168.60;44909 B15168.77;45000 B15168.20;41552 B15168.43;45239 B15168.44;45447 B15168.23;45550 B15168.24;41552 B15168.70;45239 B15168.56;45447 B15168.27;45550 B15168.28;42932 B15168.47;45766 B15168.48;45948 B15168.31;46032 B15168.32"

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
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12979 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-655419) 33554432, degreeTerms% "12979 1;12982 -1;24332 -1;25516 -1;31357 -1;32941 -1;32657 -2;35383 -2;38925 -2;39576 -2;43952 -1;44074 -1;44324 -1;44453 -1;32870 -1;35530 -1;44909 -1;45000 -1;41216 -2;41710 -2;45447 -2;45550 -2;45799 -1;45876 -1;45948 -1;46032 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12982 B15168.0;24332 B15168.1;25516 B15168.2;31357 B15168.64;32941 B15168.4;32657 B15168.5;35383 B15168.6;38925 B15168.75;39576 B15168.8;32657 B15168.9;35383 B15168.10;38925 B15168.65;39576 B15168.12;43952 B15168.13;44074 B15168.14;44324 B15168.76;44453 B15168.16;32870 B15168.17;35530 B15168.18;44909 B15168.77;45000 B15168.20;41216 B15168.21;41710 B15168.22;45447 B15168.23;45550 B15168.24;41216 B15168.25;41710 B15168.26;45447 B15168.27;45550 B15168.28;45799 B15168.29;45876 B15168.30;45948 B15168.31;46032 B15168.32"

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
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12979 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-136283) 67108864, degreeTerms% "12979 1;12981 -1;25889 -1;28641 -1;29218 -1;33494 -1;32657 -1;35383 -1;38925 -1;39576 -1;33125 -1;38430 -1;36013 -1;39967 -1;43952 -1;44074 -1;44324 -1;44453 -1;37278 -1;41056 -1;41552 -1;45239 -1;41216 -1;41710 -1;45447 -1;45550 -1;42063 -1;45678 -1;42932 -1;45766 -1;45799 -1;45876 -1;45948 -1;46032 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12981 B15168.74;25889 B15168.33;28641 B15168.34;29218 B15168.35;33494 B15168.36;32657 B15168.5;35383 B15168.6;38925 B15168.75;39576 B15168.8;33125 B15168.37;38430 B15168.38;36013 B15168.39;39967 B15168.40;43952 B15168.13;44074 B15168.14;44324 B15168.76;44453 B15168.16;37278 B15168.41;41056 B15168.42;41552 B15168.43;45239 B15168.44;41216 B15168.21;41710 B15168.22;45447 B15168.23;45550 B15168.24;42063 B15168.67;45678 B15168.46;42932 B15168.47;45766 B15168.48;45799 B15168.29;45876 B15168.30;45948 B15168.31;46032 B15168.32"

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

noncomputable def row6 : WeightedRow := ⟨mkRat (-136283) 67108864, degreeTerms% "12979 1;12981 -1;25889 -1;28641 -1;29218 -1;33494 -1;32657 -1;35383 -1;38925 -1;39576 -1;33125 -1;38430 -1;36013 -1;39967 -1;43952 -1;44074 -1;44324 -1;44453 -1;37278 -1;41056 -1;41552 -1;45239 -1;41216 -1;41710 -1;45447 -1;45550 -1;42063 -1;45678 -1;42932 -1;45766 -1;45799 -1;45876 -1;45948 -1;46032 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12979 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (61313) 16777216, degreeTerms% "12979 1;12980 -1;30454 -1;32416 -1;38467 -1;44857 -1;32870 -1;35530 -1;44909 -1;45000 -1;37278 -2;41056 -2;41552 -2;45239 -2;41216 -2;41710 -2;45447 -2;45550 -2;42063 -1;45678 -1;42932 -1;45766 -1;45799 -1;45876 -1;45948 -1;46032 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12980 B15168.0;30454 B15168.57;32416 B15168.58;38467 B15168.59;44857 B15168.60;32870 B15168.17;35530 B15168.18;44909 B15168.77;45000 B15168.20;37278 B15168.41;41056 B15168.42;41552 B15168.43;45239 B15168.44;41216 B15168.21;41710 B15168.22;45447 B15168.23;45550 B15168.24;37278 B15168.53;41056 B15168.54;41552 B15168.70;45239 B15168.56;41216 B15168.25;41710 B15168.26;45447 B15168.27;45550 B15168.28;42063 B15168.67;45678 B15168.46;42932 B15168.47;45766 B15168.48;45799 B15168.29;45876 B15168.30;45948 B15168.31;46032 B15168.32"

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
  DegreeReuse.fromVerified 4 ⟨5949, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12985 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-953975) 67108864, degreeTerms% "12985 1;12990 -1;22389 -1;23829 -1;25525 -1;32947 -1;28651 -2;33503 -2;35393 -2;39584 -2;38433 -1;39970 -1;44075 -1;44454 -1;32402 -1;44848 -1;35531 -1;45009 -1;41067 -2;45241 -2;41727 -2;45551 -2;45679 -1;45767 -1;45877 -1;46033 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12990 B15168.0;22389 B15168.61;23829 B15168.62;25525 B15168.2;32947 B15168.4;28651 B15168.34;33503 B15168.36;35393 B15168.6;39584 B15168.8;28651 B15168.50;33503 B15168.52;35393 B15168.10;39584 B15168.12;38433 B15168.38;39970 B15168.40;44075 B15168.14;44454 B15168.16;32402 B15168.58;44848 B15168.60;35531 B15168.18;45009 B15168.20;41067 B15168.42;45241 B15168.44;41727 B15168.22;45551 B15168.24;41067 B15168.54;45241 B15168.56;41727 B15168.26;45551 B15168.28;45679 B15168.46;45767 B15168.48;45877 B15168.30;46033 B15168.32"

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
  DegreeReuse.fromVerified 4 ⟨5949, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12985 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2603453) 67108864, degreeTerms% "12985 1;12989 -1;22931 -1;23829 -1;31358 -1;32947 -1;29224 -2;33503 -2;38938 -2;39584 -2;36005 -1;39970 -1;44328 -1;44454 -1;38446 -1;44848 -1;44922 -1;45009 -1;41546 -2;45241 -2;45454 -2;45551 -2;42915 -1;45767 -1;45949 -1;46033 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12989 B15168.0;22931 B15168.63;23829 B15168.62;31358 B15168.64;32947 B15168.4;29224 B15168.35;33503 B15168.36;38938 B15168.75;39584 B15168.8;29224 B15168.51;33503 B15168.52;38938 B15168.65;39584 B15168.12;36005 B15168.39;39970 B15168.40;44328 B15168.76;44454 B15168.16;38446 B15168.59;44848 B15168.60;44922 B15168.77;45009 B15168.20;41546 B15168.68;45241 B15168.44;45454 B15168.78;45551 B15168.24;41546 B15168.55;45241 B15168.56;45454 B15168.66;45551 B15168.28;42915 B15168.47;45767 B15168.48;45949 B15168.31;46033 B15168.32"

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
  DegreeReuse.fromVerified 4 ⟨5949, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12985 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-407789) 33554432, degreeTerms% "12985 1;12988 -1;24361 -1;25525 -1;31358 -1;32947 -1;32707 -2;35393 -2;38938 -2;39584 -2;43954 -1;44075 -1;44328 -1;44454 -1;32884 -1;35531 -1;44922 -1;45009 -1;41263 -2;41727 -2;45454 -2;45551 -2;45809 -1;45877 -1;45949 -1;46033 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12988 B15168.0;24361 B15168.1;25525 B15168.2;31358 B15168.64;32947 B15168.4;32707 B15168.5;35393 B15168.6;38938 B15168.75;39584 B15168.8;32707 B15168.9;35393 B15168.10;38938 B15168.65;39584 B15168.12;43954 B15168.13;44075 B15168.14;44328 B15168.76;44454 B15168.16;32884 B15168.17;35531 B15168.18;44922 B15168.77;45009 B15168.20;41263 B15168.21;41727 B15168.22;45454 B15168.78;45551 B15168.24;41263 B15168.25;41727 B15168.26;45454 B15168.66;45551 B15168.28;45809 B15168.69;45877 B15168.30;45949 B15168.31;46033 B15168.32"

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
  DegreeReuse.fromVerified 4 ⟨5949, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12985 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1839369) 67108864, degreeTerms% "12985 1;12987 -1;25917 -1;28651 -1;29224 -1;33503 -1;32707 -1;35393 -1;38938 -1;39584 -1;33155 -1;38433 -1;36005 -1;39970 -1;43954 -1;44075 -1;44328 -1;44454 -1;37295 -1;41067 -1;41546 -1;45241 -1;41263 -1;41727 -1;45454 -1;45551 -1;42080 -1;45679 -1;42915 -1;45767 -1;45809 -1;45877 -1;45949 -1;46033 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12987 B15168.74;25917 B15168.33;28651 B15168.34;29224 B15168.35;33503 B15168.36;32707 B15168.5;35393 B15168.6;38938 B15168.75;39584 B15168.8;33155 B15168.37;38433 B15168.38;36005 B15168.39;39970 B15168.40;43954 B15168.13;44075 B15168.14;44328 B15168.76;44454 B15168.16;37295 B15168.41;41067 B15168.42;41546 B15168.68;45241 B15168.44;41263 B15168.21;41727 B15168.22;45454 B15168.78;45551 B15168.24;42080 B15168.67;45679 B15168.46;42915 B15168.47;45767 B15168.48;45809 B15168.69;45877 B15168.30;45949 B15168.31;46033 B15168.32"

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

noncomputable def row12 : WeightedRow := ⟨mkRat (-1839369) 67108864, degreeTerms% "12985 1;12987 -1;25917 -1;28651 -1;29224 -1;33503 -1;32707 -1;35393 -1;38938 -1;39584 -1;33155 -1;38433 -1;36005 -1;39970 -1;43954 -1;44075 -1;44328 -1;44454 -1;37295 -1;41067 -1;41546 -1;45241 -1;41263 -1;41727 -1;45454 -1;45551 -1;42080 -1;45679 -1;42915 -1;45767 -1;45809 -1;45877 -1;45949 -1;46033 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12985 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-992011) 67108864, degreeTerms% "12985 1;12986 -1;30425 -1;32402 -1;38446 -1;44848 -1;32884 -1;35531 -1;44922 -1;45009 -1;37295 -2;41067 -2;41546 -2;45241 -2;41263 -2;41727 -2;45454 -2;45551 -2;42080 -1;45679 -1;42915 -1;45767 -1;45809 -1;45877 -1;45949 -1;46033 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12986 B15168.0;30425 B15168.57;32402 B15168.58;38446 B15168.59;44848 B15168.60;32884 B15168.17;35531 B15168.18;44922 B15168.77;45009 B15168.20;37295 B15168.41;41067 B15168.42;41546 B15168.68;45241 B15168.44;41263 B15168.21;41727 B15168.22;45454 B15168.78;45551 B15168.24;37295 B15168.53;41067 B15168.54;41546 B15168.55;45241 B15168.56;41263 B15168.25;41727 B15168.26;45454 B15168.66;45551 B15168.28;42080 B15168.67;45679 B15168.46;42915 B15168.47;45767 B15168.48;45809 B15168.69;45877 B15168.30;45949 B15168.31;46033 B15168.32"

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
  DegreeReuse.fromVerified 4 ⟨5949, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12991 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-82555) 16777216, degreeTerms% "12991 1;12997 -1;22390 -1;23831 -1;25520 -1;32948 -1;28637 -1;33504 -1;35380 -1;39585 -1;28652 -1;33507 -1;35389 -1;39587 -1;38435 -1;39976 -1;44076 -1;44457 -1;32404 -1;44852 -1;35524 -1;44997 -1;41047 -1;45244 -1;41699 -1;45552 -1;41065 -1;45246 -1;41717 -1;45553 -1;45680 -1;45768 -1;45878 -1;46034 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12997 B15168.0;22390 B15168.61;23831 B15168.62;25520 B15168.2;32948 B15168.4;28637 B15168.34;33504 B15168.36;35380 B15168.6;39585 B15168.8;28652 B15168.50;33507 B15168.52;35389 B15168.10;39587 B15168.12;38435 B15168.38;39976 B15168.40;44076 B15168.14;44457 B15168.16;32404 B15168.58;44852 B15168.60;35524 B15168.18;44997 B15168.20;41047 B15168.42;45244 B15168.44;41699 B15168.22;45552 B15168.24;41065 B15168.54;45246 B15168.56;41717 B15168.26;45553 B15168.28;45680 B15168.46;45768 B15168.48;45878 B15168.30;46034 B15168.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12991 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-617587) 67108864, degreeTerms% "12991 1;12996 -1;22936 -1;23831 -1;31360 -1;32948 -1;29228 -1;33504 -1;38940 -1;39585 -1;29232 -1;33507 -1;38943 -1;39587 -1;36009 -1;39976 -1;44331 -1;44457 -1;38454 -1;44852 -1;44902 -1;44997 -1;41553 -1;45244 -1;45439 -1;45552 -1;41555 -1;45246 -1;45453 -1;45553 -1;42920 -1;45768 -1;45950 -1;46034 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12996 B15168.0;22936 B15168.63;23831 B15168.62;31360 B15168.64;32948 B15168.4;29228 B15168.35;33504 B15168.36;38940 B15168.75;39585 B15168.8;29232 B15168.51;33507 B15168.52;38943 B15168.65;39587 B15168.12;36009 B15168.39;39976 B15168.40;44331 B15168.76;44457 B15168.16;38454 B15168.59;44852 B15168.60;44902 B15168.77;44997 B15168.20;41553 B15168.68;45244 B15168.44;45439 B15168.23;45552 B15168.24;41555 B15168.55;45246 B15168.56;45453 B15168.27;45553 B15168.28;42920 B15168.47;45768 B15168.48;45950 B15168.31;46034 B15168.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15248
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15264

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12991 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-351895) 67108864, degreeTerms% "12991 1;12995 -1;24340 -1;25520 -1;31360 -1;32948 -1;32652 -1;35380 -1;38940 -1;39585 -1;32671 -1;35389 -1;38943 -1;39587 -1;43955 -1;44076 -1;44331 -1;44457 -1;32857 -1;35524 -1;44902 -1;44997 -1;41197 -1;41699 -1;45439 -1;45552 -1;41227 -1;41717 -1;45453 -1;45553 -1;45789 -1;45878 -1;45950 -1;46034 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12995 B15168.0;24340 B15168.1;25520 B15168.2;31360 B15168.64;32948 B15168.4;32652 B15168.5;35380 B15168.6;38940 B15168.75;39585 B15168.8;32671 B15168.9;35389 B15168.10;38943 B15168.65;39587 B15168.12;43955 B15168.13;44076 B15168.14;44331 B15168.76;44457 B15168.16;32857 B15168.17;35524 B15168.18;44902 B15168.77;44997 B15168.20;41197 B15168.21;41699 B15168.22;45439 B15168.23;45552 B15168.24;41227 B15168.25;41717 B15168.26;45453 B15168.27;45553 B15168.28;45789 B15168.29;45878 B15168.30;45950 B15168.31;46034 B15168.32"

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
  DegreeReuse.fromVerified 4 ⟨5949, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12991 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-241667) 33554432, degreeTerms% "12991 1;12994 -1;25882 -1;28637 -1;29228 -1;33504 -1;32652 -1;35380 -1;38940 -1;39585 -1;33142 -1;38435 -1;36009 -1;39976 -1;43955 -1;44076 -1;44331 -1;44457 -1;37265 -1;41047 -1;41553 -1;45244 -1;41197 -1;41699 -1;45439 -1;45552 -1;42075 -1;45680 -1;42920 -1;45768 -1;45789 -1;45878 -1;45950 -1;46034 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12994 B15168.0;25882 B15168.33;28637 B15168.34;29228 B15168.35;33504 B15168.36;32652 B15168.5;35380 B15168.6;38940 B15168.75;39585 B15168.8;33142 B15168.37;38435 B15168.38;36009 B15168.39;39976 B15168.40;43955 B15168.13;44076 B15168.14;44331 B15168.76;44457 B15168.16;37265 B15168.41;41047 B15168.42;41553 B15168.68;45244 B15168.44;41197 B15168.21;41699 B15168.22;45439 B15168.23;45552 B15168.24;42075 B15168.45;45680 B15168.46;42920 B15168.47;45768 B15168.48;45789 B15168.29;45878 B15168.30;45950 B15168.31;46034 B15168.32"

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
  DegreeReuse.fromVerified 4 ⟨5949, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12991 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-432605) 67108864, degreeTerms% "12991 1;12993 -1;25918 -1;28652 -1;29232 -1;33507 -1;32671 -1;35389 -1;38943 -1;39587 -1;33142 -1;38435 -1;36009 -1;39976 -1;43955 -1;44076 -1;44331 -1;44457 -1;37300 -1;41065 -1;41555 -1;45246 -1;41227 -1;41717 -1;45453 -1;45553 -1;42075 -1;45680 -1;42920 -1;45768 -1;45789 -1;45878 -1;45950 -1;46034 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12993 B15168.0;25918 B15168.49;28652 B15168.50;29232 B15168.51;33507 B15168.52;32671 B15168.9;35389 B15168.10;38943 B15168.65;39587 B15168.12;33142 B15168.37;38435 B15168.38;36009 B15168.39;39976 B15168.40;43955 B15168.13;44076 B15168.14;44331 B15168.76;44457 B15168.16;37300 B15168.53;41065 B15168.54;41555 B15168.55;45246 B15168.56;41227 B15168.25;41717 B15168.26;45453 B15168.27;45553 B15168.28;42075 B15168.45;45680 B15168.46;42920 B15168.47;45768 B15168.48;45789 B15168.29;45878 B15168.30;45950 B15168.31;46034 B15168.32"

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
  DegreeReuse.fromVerified 4 ⟨5949, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12991 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (72619) 33554432, degreeTerms% "12991 1;12992 -1;30429 -1;32404 -1;38454 -1;44852 -1;32857 -1;35524 -1;44902 -1;44997 -1;37265 -1;41047 -1;41553 -1;45244 -1;41197 -1;41699 -1;45439 -1;45552 -1;37300 -1;41065 -1;41555 -1;45246 -1;41227 -1;41717 -1;45453 -1;45553 -1;42075 -1;45680 -1;42920 -1;45768 -1;45789 -1;45878 -1;45950 -1;46034 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12992 B15168.0;30429 B15168.57;32404 B15168.58;38454 B15168.59;44852 B15168.60;32857 B15168.17;35524 B15168.18;44902 B15168.77;44997 B15168.20;37265 B15168.41;41047 B15168.42;41553 B15168.68;45244 B15168.44;41197 B15168.21;41699 B15168.22;45439 B15168.23;45552 B15168.24;37300 B15168.53;41065 B15168.54;41555 B15168.55;45246 B15168.56;41227 B15168.25;41717 B15168.26;45453 B15168.27;45553 B15168.28;42075 B15168.45;45680 B15168.46;42920 B15168.47;45768 B15168.48;45789 B15168.29;45878 B15168.30;45950 B15168.31;46034 B15168.32"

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
  DegreeReuse.fromVerified 4 ⟨5949, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12998 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-781233) 33554432, degreeTerms% "12998 1;13003 -1;22391 -1;23832 -1;25526 -1;32950 -1;28642 -2;33505 -2;35392 -2;39589 -2;38434 -1;39974 -1;44077 -1;44458 -1;32406 -1;44853 -1;35533 -1;45006 -1;41058 -2;45245 -2;41724 -2;45554 -2;45681 -1;45769 -1;45879 -1;46035 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13003 B15168.0;22391 B15168.61;23832 B15168.62;25526 B15168.2;32950 B15168.4;28642 B15168.34;33505 B15168.36;35392 B15168.6;39589 B15168.8;28642 B15168.50;33505 B15168.52;35392 B15168.10;39589 B15168.12;38434 B15168.38;39974 B15168.40;44077 B15168.14;44458 B15168.16;32406 B15168.58;44853 B15168.60;35533 B15168.18;45006 B15168.20;41058 B15168.42;45245 B15168.44;41724 B15168.22;45554 B15168.24;41058 B15168.54;45245 B15168.56;41724 B15168.26;45554 B15168.28;45681 B15168.46;45769 B15168.48;45879 B15168.30;46035 B15168.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12998 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-308077) 33554432, degreeTerms% "12998 1;13002 -1;22935 -1;23832 -1;31364 -1;32950 -1;29227 -2;33505 -2;38941 -2;39589 -2;36007 -1;39974 -1;44330 -1;44458 -1;38452 -1;44853 -1;44920 -1;45006 -1;41550 -2;45245 -2;45455 -2;45554 -2;42918 -1;45769 -1;45951 -1;46035 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13002 B15168.0;22935 B15168.63;23832 B15168.62;31364 B15168.64;32950 B15168.4;29227 B15168.35;33505 B15168.36;38941 B15168.75;39589 B15168.8;29227 B15168.51;33505 B15168.52;38941 B15168.65;39589 B15168.12;36007 B15168.39;39974 B15168.40;44330 B15168.76;44458 B15168.16;38452 B15168.59;44853 B15168.60;44920 B15168.77;45006 B15168.20;41550 B15168.68;45245 B15168.44;45455 B15168.23;45554 B15168.24;41550 B15168.55;45245 B15168.56;45455 B15168.27;45554 B15168.28;42918 B15168.47;45769 B15168.48;45951 B15168.31;46035 B15168.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12998 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1201101) 67108864, degreeTerms% "12998 1;13001 -1;24362 -1;25526 -1;31364 -1;32950 -1;32692 -2;35392 -2;38941 -2;39589 -2;43957 -1;44077 -1;44330 -1;44458 -1;32888 -1;35533 -1;44920 -1;45006 -1;41260 -2;41724 -2;45455 -2;45554 -2;45810 -1;45879 -1;45951 -1;46035 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13001 B15168.0;24362 B15168.1;25526 B15168.2;31364 B15168.64;32950 B15168.4;32692 B15168.5;35392 B15168.6;38941 B15168.75;39589 B15168.8;32692 B15168.9;35392 B15168.10;38941 B15168.65;39589 B15168.12;43957 B15168.13;44077 B15168.14;44330 B15168.76;44458 B15168.16;32888 B15168.17;35533 B15168.18;44920 B15168.77;45006 B15168.20;41260 B15168.21;41724 B15168.22;45455 B15168.23;45554 B15168.24;41260 B15168.25;41724 B15168.26;45455 B15168.27;45554 B15168.28;45810 B15168.69;45879 B15168.30;45951 B15168.31;46035 B15168.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12998 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-963263) 67108864, degreeTerms% "12998 1;13000 -1;25890 -1;28642 -1;29227 -1;33505 -1;32692 -1;35392 -1;38941 -1;39589 -1;33124 -1;38434 -1;36007 -1;39974 -1;43957 -1;44077 -1;44330 -1;44458 -1;37274 -1;41058 -1;41550 -1;45245 -1;41260 -1;41724 -1;45455 -1;45554 -1;42061 -1;45681 -1;42918 -1;45769 -1;45810 -1;45879 -1;45951 -1;46035 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13000 B15168.74;25890 B15168.33;28642 B15168.34;29227 B15168.35;33505 B15168.36;32692 B15168.5;35392 B15168.6;38941 B15168.75;39589 B15168.8;33124 B15168.37;38434 B15168.38;36007 B15168.39;39974 B15168.40;43957 B15168.13;44077 B15168.14;44330 B15168.76;44458 B15168.16;37274 B15168.41;41058 B15168.42;41550 B15168.68;45245 B15168.44;41260 B15168.21;41724 B15168.22;45455 B15168.23;45554 B15168.24;42061 B15168.67;45681 B15168.46;42918 B15168.47;45769 B15168.48;45810 B15168.69;45879 B15168.30;45951 B15168.31;46035 B15168.32"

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

noncomputable def row8 : WeightedRow := ⟨mkRat (-963263) 67108864, degreeTerms% "12998 1;13000 -1;25890 -1;28642 -1;29227 -1;33505 -1;32692 -1;35392 -1;38941 -1;39589 -1;33124 -1;38434 -1;36007 -1;39974 -1;43957 -1;44077 -1;44330 -1;44458 -1;37274 -1;41058 -1;41550 -1;45245 -1;41260 -1;41724 -1;45455 -1;45554 -1;42061 -1;45681 -1;42918 -1;45769 -1;45810 -1;45879 -1;45951 -1;46035 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12998 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-271525) 16777216, degreeTerms% "12998 1;12999 -1;30431 -1;32406 -1;38452 -1;44853 -1;32888 -1;35533 -1;44920 -1;45006 -1;37274 -2;41058 -2;41550 -2;45245 -2;41260 -2;41724 -2;45455 -2;45554 -2;42061 -1;45681 -1;42918 -1;45769 -1;45810 -1;45879 -1;45951 -1;46035 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12999 B15168.0;30431 B15168.57;32406 B15168.58;38452 B15168.59;44853 B15168.60;32888 B15168.17;35533 B15168.18;44920 B15168.77;45006 B15168.20;37274 B15168.41;41058 B15168.42;41550 B15168.68;45245 B15168.44;41260 B15168.21;41724 B15168.22;45455 B15168.23;45554 B15168.24;37274 B15168.53;41058 B15168.54;41550 B15168.55;45245 B15168.56;41260 B15168.25;41724 B15168.26;45455 B15168.27;45554 B15168.28;42061 B15168.67;45681 B15168.46;42918 B15168.47;45769 B15168.48;45810 B15168.69;45879 B15168.30;45951 B15168.31;46035 B15168.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13004 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-817087) 67108864, degreeTerms% "13004 1;13010 -1;22392 -1;23833 -1;25517 -1;32951 -1;28633 -1;33508 -1;35376 -1;39590 -1;28653 -1;33517 -1;35385 -1;39599 -1;38440 -1;40002 -1;44078 -1;44468 -1;32411 -1;44861 -1;35521 -1;44992 -1;41042 -1;45256 -1;41692 -1;45555 -1;41064 -1;45261 -1;41713 -1;45558 -1;45682 -1;45770 -1;45880 -1;46036 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13010 B15168.0;22392 B15168.61;23833 B15168.62;25517 B15168.2;32951 B15168.4;28633 B15168.34;33508 B15168.36;35376 B15168.6;39590 B15168.8;28653 B15168.50;33517 B15168.52;35385 B15168.10;39599 B15168.12;38440 B15168.38;40002 B15168.40;44078 B15168.14;44468 B15168.16;32411 B15168.58;44861 B15168.60;35521 B15168.18;44992 B15168.20;41042 B15168.42;45256 B15168.44;41692 B15168.22;45555 B15168.24;41064 B15168.54;45261 B15168.56;41713 B15168.26;45558 B15168.28;45682 B15168.46;45770 B15168.48;45880 B15168.30;46036 B15168.32"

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
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13004 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-118115) 8388608, degreeTerms% "13004 1;13009 -1;22953 -1;23833 -1;31365 -1;32951 -1;29254 -1;33508 -1;38945 -1;39590 -1;29268 -1;33517 -1;38952 -1;39599 -1;36027 -1;40002 -1;44336 -1;44468 -1;38492 -1;44861 -1;44893 -1;44992 -1;41568 -1;45256 -1;45431 -1;45555 -1;41586 -1;45261 -1;45450 -1;45558 -1;42948 -1;45770 -1;45952 -1;46036 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13009 B15168.0;22953 B15168.63;23833 B15168.62;31365 B15168.64;32951 B15168.4;29254 B15168.35;33508 B15168.36;38945 B15168.7;39590 B15168.8;29268 B15168.51;33517 B15168.52;38952 B15168.11;39599 B15168.12;36027 B15168.39;40002 B15168.40;44336 B15168.15;44468 B15168.16;38492 B15168.59;44861 B15168.60;44893 B15168.77;44992 B15168.20;41568 B15168.43;45256 B15168.44;45431 B15168.23;45555 B15168.24;41586 B15168.55;45261 B15168.56;45450 B15168.27;45558 B15168.28;42948 B15168.47;45770 B15168.48;45952 B15168.31;46036 B15168.32"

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
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13004 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-786157) 67108864, degreeTerms% "13004 1;13008 -1;24333 -1;25517 -1;31365 -1;32951 -1;32642 -1;35376 -1;38945 -1;39590 -1;32663 -1;35385 -1;38952 -1;39599 -1;43959 -1;44078 -1;44336 -1;44468 -1;32852 -1;35521 -1;44893 -1;44992 -1;41186 -1;41692 -1;45431 -1;45555 -1;41219 -1;41713 -1;45450 -1;45558 -1;45781 -1;45880 -1;45952 -1;46036 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13008 B15168.0;24333 B15168.1;25517 B15168.2;31365 B15168.64;32951 B15168.4;32642 B15168.5;35376 B15168.6;38945 B15168.7;39590 B15168.8;32663 B15168.9;35385 B15168.10;38952 B15168.11;39599 B15168.12;43959 B15168.13;44078 B15168.14;44336 B15168.15;44468 B15168.16;32852 B15168.17;35521 B15168.18;44893 B15168.77;44992 B15168.20;41186 B15168.21;41692 B15168.22;45431 B15168.23;45555 B15168.24;41219 B15168.25;41713 B15168.26;45450 B15168.27;45558 B15168.28;45781 B15168.29;45880 B15168.30;45952 B15168.31;46036 B15168.32"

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
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13004 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-20879) 1048576, degreeTerms% "13004 1;13007 -1;25875 -1;28633 -1;29254 -1;33508 -1;32642 -1;35376 -1;38945 -1;39590 -1;33137 -1;38440 -1;36027 -1;40002 -1;43959 -1;44078 -1;44336 -1;44468 -1;37261 -1;41042 -1;41568 -1;45256 -1;41186 -1;41692 -1;45431 -1;45555 -1;42071 -1;45682 -1;42948 -1;45770 -1;45781 -1;45880 -1;45952 -1;46036 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13007 B15168.0;25875 B15168.33;28633 B15168.34;29254 B15168.35;33508 B15168.36;32642 B15168.5;35376 B15168.6;38945 B15168.7;39590 B15168.8;33137 B15168.37;38440 B15168.38;36027 B15168.39;40002 B15168.40;43959 B15168.13;44078 B15168.14;44336 B15168.15;44468 B15168.16;37261 B15168.41;41042 B15168.42;41568 B15168.43;45256 B15168.44;41186 B15168.21;41692 B15168.22;45431 B15168.23;45555 B15168.24;42071 B15168.45;45682 B15168.46;42948 B15168.47;45770 B15168.48;45781 B15168.29;45880 B15168.30;45952 B15168.31;46036 B15168.32"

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
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13004 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-582673) 33554432, degreeTerms% "13004 1;13006 -1;25919 -1;28653 -1;29268 -1;33517 -1;32663 -1;35385 -1;38952 -1;39599 -1;33137 -1;38440 -1;36027 -1;40002 -1;43959 -1;44078 -1;44336 -1;44468 -1;37315 -1;41064 -1;41586 -1;45261 -1;41219 -1;41713 -1;45450 -1;45558 -1;42071 -1;45682 -1;42948 -1;45770 -1;45781 -1;45880 -1;45952 -1;46036 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13006 B15168.0;25919 B15168.49;28653 B15168.50;29268 B15168.51;33517 B15168.52;32663 B15168.9;35385 B15168.10;38952 B15168.11;39599 B15168.12;33137 B15168.37;38440 B15168.38;36027 B15168.39;40002 B15168.40;43959 B15168.13;44078 B15168.14;44336 B15168.15;44468 B15168.16;37315 B15168.53;41064 B15168.54;41586 B15168.55;45261 B15168.56;41219 B15168.25;41713 B15168.26;45450 B15168.27;45558 B15168.28;42071 B15168.45;45682 B15168.46;42948 B15168.47;45770 B15168.48;45781 B15168.29;45880 B15168.30;45952 B15168.31;46036 B15168.32"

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
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13004 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1545309) 67108864, degreeTerms% "13004 1;13005 -1;30449 -1;32411 -1;38492 -1;44861 -1;32852 -1;35521 -1;44893 -1;44992 -1;37261 -1;41042 -1;41568 -1;45256 -1;41186 -1;41692 -1;45431 -1;45555 -1;37315 -1;41064 -1;41586 -1;45261 -1;41219 -1;41713 -1;45450 -1;45558 -1;42071 -1;45682 -1;42948 -1;45770 -1;45781 -1;45880 -1;45952 -1;46036 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13005 B15168.0;30449 B15168.57;32411 B15168.58;38492 B15168.59;44861 B15168.60;32852 B15168.17;35521 B15168.18;44893 B15168.77;44992 B15168.20;37261 B15168.41;41042 B15168.42;41568 B15168.43;45256 B15168.44;41186 B15168.21;41692 B15168.22;45431 B15168.23;45555 B15168.24;37315 B15168.53;41064 B15168.54;41586 B15168.55;45261 B15168.56;41219 B15168.25;41713 B15168.26;45450 B15168.27;45558 B15168.28;42071 B15168.45;45682 B15168.46;42948 B15168.47;45770 B15168.48;45781 B15168.29;45880 B15168.30;45952 B15168.31;46036 B15168.32"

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

end EN.Certificate.ReplayDegreeRows.Rows15264
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15280

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13011 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2438883) 67108864, degreeTerms% "13011 1;13016 -1;22393 -1;23834 -1;25518 -1;32952 -1;28638 -2;33511 -2;35378 -2;39592 -2;38442 -1;40003 -1;44079 -1;44469 -1;32412 -1;44862 -1;35522 -1;44994 -1;41046 -2;45258 -2;41695 -2;45556 -2;45683 -1;45771 -1;45881 -1;46037 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13016 B15168.0;22393 B15168.61;23834 B15168.62;25518 B15168.2;32952 B15168.4;28638 B15168.34;33511 B15168.36;35378 B15168.6;39592 B15168.8;28638 B15168.50;33511 B15168.52;35378 B15168.10;39592 B15168.12;38442 B15168.38;40003 B15168.40;44079 B15168.14;44469 B15168.16;32412 B15168.58;44862 B15168.60;35522 B15168.18;44994 B15168.20;41046 B15168.42;45258 B15168.44;41695 B15168.22;45556 B15168.24;41046 B15168.54;45258 B15168.56;41695 B15168.26;45556 B15168.28;45683 B15168.46;45771 B15168.48;45881 B15168.30;46037 B15168.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13011 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2266681) 67108864, degreeTerms% "13011 1;13015 -1;22954 -1;23834 -1;31366 -1;32952 -1;29258 -2;33511 -2;38947 -2;39592 -2;36029 -1;40003 -1;44337 -1;44469 -1;38493 -1;44862 -1;44896 -1;44994 -1;41575 -2;45258 -2;45434 -2;45556 -2;42949 -1;45771 -1;45953 -1;46037 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13015 B15168.0;22954 B15168.63;23834 B15168.62;31366 B15168.64;32952 B15168.4;29258 B15168.35;33511 B15168.36;38947 B15168.7;39592 B15168.8;29258 B15168.51;33511 B15168.52;38947 B15168.11;39592 B15168.12;36029 B15168.39;40003 B15168.40;44337 B15168.15;44469 B15168.16;38493 B15168.59;44862 B15168.60;44896 B15168.77;44994 B15168.20;41575 B15168.43;45258 B15168.44;45434 B15168.23;45556 B15168.24;41575 B15168.70;45258 B15168.56;45434 B15168.27;45556 B15168.28;42949 B15168.47;45771 B15168.48;45953 B15168.31;46037 B15168.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13011 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1955035) 67108864, degreeTerms% "13011 1;13014 -1;24334 -1;25518 -1;31366 -1;32952 -1;32644 -2;35378 -2;38947 -2;39592 -2;43960 -1;44079 -1;44337 -1;44469 -1;32853 -1;35522 -1;44896 -1;44994 -1;41189 -2;41695 -2;45434 -2;45556 -2;45782 -1;45881 -1;45953 -1;46037 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13014 B15168.0;24334 B15168.1;25518 B15168.2;31366 B15168.64;32952 B15168.4;32644 B15168.5;35378 B15168.6;38947 B15168.7;39592 B15168.8;32644 B15168.9;35378 B15168.10;38947 B15168.11;39592 B15168.12;43960 B15168.13;44079 B15168.14;44337 B15168.15;44469 B15168.16;32853 B15168.17;35522 B15168.18;44896 B15168.77;44994 B15168.20;41189 B15168.21;41695 B15168.22;45434 B15168.23;45556 B15168.24;41189 B15168.25;41695 B15168.26;45434 B15168.27;45556 B15168.28;45782 B15168.29;45881 B15168.30;45953 B15168.31;46037 B15168.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13011 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-771735) 33554432, degreeTerms% "13011 1;13013 -1;25883 -1;28638 -1;29258 -1;33511 -1;32644 -1;35378 -1;38947 -1;39592 -1;33139 -1;38442 -1;36029 -1;40003 -1;43960 -1;44079 -1;44337 -1;44469 -1;37270 -1;41046 -1;41575 -1;45258 -1;41189 -1;41695 -1;45434 -1;45556 -1;42073 -1;45683 -1;42949 -1;45771 -1;45782 -1;45881 -1;45953 -1;46037 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13013 B15168.74;25883 B15168.33;28638 B15168.34;29258 B15168.35;33511 B15168.36;32644 B15168.5;35378 B15168.6;38947 B15168.7;39592 B15168.8;33139 B15168.37;38442 B15168.38;36029 B15168.39;40003 B15168.40;43960 B15168.13;44079 B15168.14;44337 B15168.15;44469 B15168.16;37270 B15168.41;41046 B15168.42;41575 B15168.43;45258 B15168.44;41189 B15168.21;41695 B15168.22;45434 B15168.23;45556 B15168.24;42073 B15168.45;45683 B15168.46;42949 B15168.47;45771 B15168.48;45782 B15168.29;45881 B15168.30;45953 B15168.31;46037 B15168.32"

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

noncomputable def row4 : WeightedRow := ⟨mkRat (-771735) 33554432, degreeTerms% "13011 1;13013 -1;25883 -1;28638 -1;29258 -1;33511 -1;32644 -1;35378 -1;38947 -1;39592 -1;33139 -1;38442 -1;36029 -1;40003 -1;43960 -1;44079 -1;44337 -1;44469 -1;37270 -1;41046 -1;41575 -1;45258 -1;41189 -1;41695 -1;45434 -1;45556 -1;42073 -1;45683 -1;42949 -1;45771 -1;45782 -1;45881 -1;45953 -1;46037 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13011 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1050307) 33554432, degreeTerms% "13011 1;13012 -1;30450 -1;32412 -1;38493 -1;44862 -1;32853 -1;35522 -1;44896 -1;44994 -1;37270 -2;41046 -2;41575 -2;45258 -2;41189 -2;41695 -2;45434 -2;45556 -2;42073 -1;45683 -1;42949 -1;45771 -1;45782 -1;45881 -1;45953 -1;46037 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13012 B15168.0;30450 B15168.57;32412 B15168.58;38493 B15168.59;44862 B15168.60;32853 B15168.17;35522 B15168.18;44896 B15168.77;44994 B15168.20;37270 B15168.41;41046 B15168.42;41575 B15168.43;45258 B15168.44;41189 B15168.21;41695 B15168.22;45434 B15168.23;45556 B15168.24;37270 B15168.53;41046 B15168.54;41575 B15168.70;45258 B15168.56;41189 B15168.25;41695 B15168.26;45434 B15168.27;45556 B15168.28;42073 B15168.45;45683 B15168.46;42949 B15168.47;45771 B15168.48;45782 B15168.29;45881 B15168.30;45953 B15168.31;46037 B15168.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13017 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1148287) 67108864, degreeTerms% "13017 1;13023 -1;22394 -1;23835 -1;25521 -1;32954 -1;28634 -1;33509 -1;35379 -1;39594 -1;28643 -1;33514 -1;35387 -1;39601 -1;38438 -1;39997 -1;44080 -1;44470 -1;32414 -1;44863 -1;35525 -1;44995 -1;41044 -1;45257 -1;41697 -1;45557 -1;41057 -1;45260 -1;41715 -1;45559 -1;45684 -1;45772 -1;45882 -1;46038 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13023 B15168.0;22394 B15168.61;23835 B15168.62;25521 B15168.2;32954 B15168.4;28634 B15168.34;33509 B15168.36;35379 B15168.6;39594 B15168.8;28643 B15168.50;33514 B15168.52;35387 B15168.10;39601 B15168.12;38438 B15168.38;39997 B15168.40;44080 B15168.14;44470 B15168.16;32414 B15168.58;44863 B15168.60;35525 B15168.18;44995 B15168.20;41044 B15168.42;45257 B15168.44;41697 B15168.22;45557 B15168.24;41057 B15168.54;45260 B15168.56;41715 B15168.26;45559 B15168.28;45684 B15168.46;45772 B15168.48;45882 B15168.30;46038 B15168.32"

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
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13017 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1016681) 67108864, degreeTerms% "13017 1;13022 -1;22952 -1;23835 -1;31371 -1;32954 -1;29249 -1;33509 -1;38946 -1;39594 -1;29253 -1;33514 -1;38950 -1;39601 -1;36020 -1;39997 -1;44334 -1;44470 -1;38487 -1;44863 -1;44901 -1;44995 -1;41548 -1;45257 -1;45436 -1;45557 -1;41557 -1;45260 -1;45451 -1;45559 -1;42938 -1;45772 -1;45954 -1;46038 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13022 B15168.0;22952 B15168.63;23835 B15168.62;31371 B15168.64;32954 B15168.4;29249 B15168.35;33509 B15168.36;38946 B15168.75;39594 B15168.8;29253 B15168.51;33514 B15168.52;38950 B15168.65;39601 B15168.12;36020 B15168.39;39997 B15168.40;44334 B15168.76;44470 B15168.16;38487 B15168.59;44863 B15168.60;44901 B15168.77;44995 B15168.20;41548 B15168.43;45257 B15168.44;45436 B15168.23;45557 B15168.24;41557 B15168.70;45260 B15168.56;45451 B15168.27;45559 B15168.28;42938 B15168.47;45772 B15168.48;45954 B15168.31;46038 B15168.32"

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
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13017 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-575077) 33554432, degreeTerms% "13017 1;13021 -1;24341 -1;25521 -1;31371 -1;32954 -1;32647 -1;35379 -1;38946 -1;39594 -1;32666 -1;35387 -1;38950 -1;39601 -1;43962 -1;44080 -1;44334 -1;44470 -1;32862 -1;35525 -1;44901 -1;44995 -1;41195 -1;41697 -1;45436 -1;45557 -1;41225 -1;41715 -1;45451 -1;45559 -1;45792 -1;45882 -1;45954 -1;46038 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13021 B15168.0;24341 B15168.1;25521 B15168.2;31371 B15168.64;32954 B15168.4;32647 B15168.5;35379 B15168.6;38946 B15168.75;39594 B15168.8;32666 B15168.9;35387 B15168.10;38950 B15168.65;39601 B15168.12;43962 B15168.13;44080 B15168.14;44334 B15168.76;44470 B15168.16;32862 B15168.17;35525 B15168.18;44901 B15168.77;44995 B15168.20;41195 B15168.21;41697 B15168.22;45436 B15168.23;45557 B15168.24;41225 B15168.25;41715 B15168.26;45451 B15168.27;45559 B15168.28;45792 B15168.29;45882 B15168.30;45954 B15168.31;46038 B15168.32"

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
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13017 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-986333) 67108864, degreeTerms% "13017 1;13020 -1;25876 -1;28634 -1;29249 -1;33509 -1;32647 -1;35379 -1;38946 -1;39594 -1;33121 -1;38438 -1;36020 -1;39997 -1;43962 -1;44080 -1;44334 -1;44470 -1;37262 -1;41044 -1;41548 -1;45257 -1;41195 -1;41697 -1;45436 -1;45557 -1;42060 -1;45684 -1;42938 -1;45772 -1;45792 -1;45882 -1;45954 -1;46038 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13020 B15168.0;25876 B15168.33;28634 B15168.34;29249 B15168.35;33509 B15168.36;32647 B15168.5;35379 B15168.6;38946 B15168.75;39594 B15168.8;33121 B15168.37;38438 B15168.38;36020 B15168.39;39997 B15168.40;43962 B15168.13;44080 B15168.14;44334 B15168.76;44470 B15168.16;37262 B15168.41;41044 B15168.42;41548 B15168.43;45257 B15168.44;41195 B15168.21;41697 B15168.22;45436 B15168.23;45557 B15168.24;42060 B15168.45;45684 B15168.46;42938 B15168.47;45772 B15168.48;45792 B15168.29;45882 B15168.30;45954 B15168.31;46038 B15168.32"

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
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13017 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1073993) 67108864, degreeTerms% "13017 1;13019 -1;25891 -1;28643 -1;29253 -1;33514 -1;32666 -1;35387 -1;38950 -1;39601 -1;33121 -1;38438 -1;36020 -1;39997 -1;43962 -1;44080 -1;44334 -1;44470 -1;37279 -1;41057 -1;41557 -1;45260 -1;41225 -1;41715 -1;45451 -1;45559 -1;42060 -1;45684 -1;42938 -1;45772 -1;45792 -1;45882 -1;45954 -1;46038 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13019 B15168.0;25891 B15168.49;28643 B15168.50;29253 B15168.51;33514 B15168.52;32666 B15168.9;35387 B15168.10;38950 B15168.65;39601 B15168.12;33121 B15168.37;38438 B15168.38;36020 B15168.39;39997 B15168.40;43962 B15168.13;44080 B15168.14;44334 B15168.76;44470 B15168.16;37279 B15168.53;41057 B15168.54;41557 B15168.70;45260 B15168.56;41225 B15168.25;41715 B15168.26;45451 B15168.27;45559 B15168.28;42060 B15168.45;45684 B15168.46;42938 B15168.47;45772 B15168.48;45792 B15168.29;45882 B15168.30;45954 B15168.31;46038 B15168.32"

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
  DegreeReuse.fromVerified 4 ⟨5949, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13017 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-253647) 33554432, degreeTerms% "13017 1;13018 -1;30452 -1;32414 -1;38487 -1;44863 -1;32862 -1;35525 -1;44901 -1;44995 -1;37262 -1;41044 -1;41548 -1;45257 -1;41195 -1;41697 -1;45436 -1;45557 -1;37279 -1;41057 -1;41557 -1;45260 -1;41225 -1;41715 -1;45451 -1;45559 -1;42060 -1;45684 -1;42938 -1;45772 -1;45792 -1;45882 -1;45954 -1;46038 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13018 B15168.0;30452 B15168.57;32414 B15168.58;38487 B15168.59;44863 B15168.60;32862 B15168.17;35525 B15168.18;44901 B15168.77;44995 B15168.20;37262 B15168.41;41044 B15168.42;41548 B15168.43;45257 B15168.44;41195 B15168.21;41697 B15168.22;45436 B15168.23;45557 B15168.24;37279 B15168.53;41057 B15168.54;41557 B15168.70;45260 B15168.56;41225 B15168.25;41715 B15168.26;45451 B15168.27;45559 B15168.28;42060 B15168.45;45684 B15168.46;42938 B15168.47;45772 B15168.48;45792 B15168.29;45882 B15168.30;45954 B15168.31;46038 B15168.32"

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
  DegreeReuse.fromVerified 4 ⟨5949, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13024 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-542041) 67108864, degreeTerms% "13024 1;13029 -1;22395 -1;23836 -1;25527 -1;32957 -1;28639 -2;33512 -2;35390 -2;39604 -2;38437 -1;39995 -1;44082 -1;44471 -1;32417 -1;44864 -1;35534 -1;45004 -1;41055 -2;45259 -2;41722 -2;45560 -2;45685 -1;45773 -1;45883 -1;46039 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13029 B15168.0;22395 B15168.61;23836 B15168.62;25527 B15168.2;32957 B15168.4;28639 B15168.34;33512 B15168.36;35390 B15168.6;39604 B15168.8;28639 B15168.50;33512 B15168.52;35390 B15168.10;39604 B15168.12;38437 B15168.38;39995 B15168.40;44082 B15168.14;44471 B15168.16;32417 B15168.58;44864 B15168.60;35534 B15168.18;45004 B15168.20;41055 B15168.42;45259 B15168.44;41722 B15168.22;45560 B15168.24;41055 B15168.54;45259 B15168.56;41722 B15168.26;45560 B15168.28;45685 B15168.46;45773 B15168.48;45883 B15168.30;46039 B15168.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13024 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-553251) 33554432, degreeTerms% "13024 1;13028 -1;22951 -1;23836 -1;31375 -1;32957 -1;29248 -2;33512 -2;38948 -2;39604 -2;36018 -1;39995 -1;44333 -1;44471 -1;38485 -1;44864 -1;44919 -1;45004 -1;41546 -2;45259 -2;45454 -2;45560 -2;42936 -1;45773 -1;45955 -1;46039 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13028 B15168.0;22951 B15168.63;23836 B15168.62;31375 B15168.3;32957 B15168.4;29248 B15168.35;33512 B15168.36;38948 B15168.75;39604 B15168.8;29248 B15168.51;33512 B15168.52;38948 B15168.65;39604 B15168.12;36018 B15168.39;39995 B15168.40;44333 B15168.76;44471 B15168.16;38485 B15168.59;44864 B15168.60;44919 B15168.19;45004 B15168.20;41546 B15168.43;45259 B15168.44;45454 B15168.23;45560 B15168.24;41546 B15168.70;45259 B15168.56;45454 B15168.27;45560 B15168.28;42936 B15168.47;45773 B15168.48;45955 B15168.31;46039 B15168.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13024 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-180889) 16777216, degreeTerms% "13024 1;13027 -1;24363 -1;25527 -1;31375 -1;32957 -1;32687 -2;35390 -2;38948 -2;39604 -2;43968 -1;44082 -1;44333 -1;44471 -1;32899 -1;35534 -1;44919 -1;45004 -1;41258 -2;41722 -2;45454 -2;45560 -2;45811 -1;45883 -1;45955 -1;46039 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13027 B15168.0;24363 B15168.1;25527 B15168.2;31375 B15168.3;32957 B15168.4;32687 B15168.5;35390 B15168.6;38948 B15168.75;39604 B15168.8;32687 B15168.9;35390 B15168.10;38948 B15168.65;39604 B15168.12;43968 B15168.13;44082 B15168.14;44333 B15168.76;44471 B15168.16;32899 B15168.17;35534 B15168.18;44919 B15168.19;45004 B15168.20;41258 B15168.21;41722 B15168.22;45454 B15168.23;45560 B15168.24;41258 B15168.25;41722 B15168.26;45454 B15168.27;45560 B15168.28;45811 B15168.69;45883 B15168.30;45955 B15168.31;46039 B15168.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05949.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5949, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13024 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1112829) 67108864, degreeTerms% "13024 1;13026 -1;25884 -1;28639 -1;29248 -1;33512 -1;32687 -1;35390 -1;38948 -1;39604 -1;33119 -1;38437 -1;36018 -1;39995 -1;43968 -1;44082 -1;44333 -1;44471 -1;37271 -1;41055 -1;41546 -1;45259 -1;41258 -1;41722 -1;45454 -1;45560 -1;42058 -1;45685 -1;42936 -1;45773 -1;45811 -1;45883 -1;45955 -1;46039 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13026 B15168.74;25884 B15168.33;28639 B15168.34;29248 B15168.35;33512 B15168.36;32687 B15168.5;35390 B15168.6;38948 B15168.75;39604 B15168.8;33119 B15168.37;38437 B15168.38;36018 B15168.39;39995 B15168.40;43968 B15168.13;44082 B15168.14;44333 B15168.76;44471 B15168.16;37271 B15168.41;41055 B15168.42;41546 B15168.43;45259 B15168.44;41258 B15168.21;41722 B15168.22;45454 B15168.23;45560 B15168.24;42058 B15168.67;45685 B15168.46;42936 B15168.47;45773 B15168.48;45811 B15168.69;45883 B15168.30;45955 B15168.31;46039 B15168.32"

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

end EN.Certificate.ReplayDegreeRows.Rows15280
end
