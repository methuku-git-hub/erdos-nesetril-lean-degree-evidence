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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows15552
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P024
public import ENReplay.Keys.P038
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P043
public import ENReplay.Keys.P045
public import ENReplay.Keys.P048
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P058
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072
public import ENReplay.Keys.P073
public import ENReplay.Keys.P074

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows15552

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13281 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-961747) 67108864, degreeTerms% "13281 1;13285 -1;24405 -1;25556 -1;31726 -1;33047 -1;32825 -1;35411 -1;39067 -1;39734 -1;32835 -1;35434 -1;39077 -1;39755 -1;43999 -1;44128 -1;44432 -1;44546 -1;33012 -1;35557 -1;44941 -1;45027 -1;41324 -1;41752 -1;45479 -1;45585 -1;41342 -1;41794 -1;45512 -1;45599 -1;45867 -1;46069 -1;46122 -1;46181 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13285 B15552.0;24405 B15552.1;25556 B15552.2;31726 B15552.3;33047 B15552.4;32825 B15552.5;35411 B15552.6;39067 B15552.7;39734 B15552.8;32835 B15552.9;35434 B15552.10;39077 B15552.11;39755 B15552.12;43999 B15552.13;44128 B15552.14;44432 B15552.15;44546 B15552.16;33012 B15552.17;35557 B15552.18;44941 B15552.19;45027 B15552.20;41324 B15552.21;41752 B15552.22;45479 B15552.23;45585 B15552.24;41342 B15552.25;41794 B15552.26;45512 B15552.27;45599 B15552.28;45867 B15552.29;46069 B15552.30;46122 B15552.31;46181 B15552.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13281 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1267931) 67108864, degreeTerms% "13281 1;13284 -1;26775 -1;28848 -1;31816 -1;33762 -1;32825 -1;35411 -1;39067 -1;39734 -1;38197 -1;38678 -1;39981 -1;40518 -1;43999 -1;44128 -1;44432 -1;44546 -1;38956 -1;41078 -1;45178 -1;45270 -1;41324 -1;41752 -1;45479 -1;45585 -1;45654 -1;45712 -1;45916 -1;46000 -1;45867 -1;46069 -1;46122 -1;46181 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13284 B15552.0;26775 B15552.33;28848 B15552.34;31816 B15552.35;33762 B15552.36;32825 B15552.5;35411 B15552.6;39067 B15552.7;39734 B15552.8;38197 B15552.37;38678 B15552.38;39981 B15552.39;40518 B15552.40;43999 B15552.13;44128 B15552.14;44432 B15552.15;44546 B15552.16;38956 B15552.41;41078 B15552.42;45178 B15552.43;45270 B15552.44;41324 B15552.21;41752 B15552.22;45479 B15552.23;45585 B15552.24;45654 B15552.45;45712 B15552.46;45916 B15552.47;46000 B15552.48;45867 B15552.29;46069 B15552.30;46122 B15552.31;46181 B15552.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13281 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-868299) 67108864, degreeTerms% "13281 1;13283 -1;26798 -1;28878 -1;31829 -1;33783 -1;32835 -1;35434 -1;39077 -1;39755 -1;38197 -1;38678 -1;39981 -1;40518 -1;43999 -1;44128 -1;44432 -1;44546 -1;38984 -1;41103 -1;45220 -1;45282 -1;41342 -1;41794 -1;45512 -1;45599 -1;45654 -1;45712 -1;45916 -1;46000 -1;45867 -1;46069 -1;46122 -1;46181 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13283 B15552.0;26798 B15552.49;28878 B15552.50;31829 B15552.51;33783 B15552.52;32835 B15552.9;35434 B15552.10;39077 B15552.11;39755 B15552.12;38197 B15552.37;38678 B15552.38;39981 B15552.39;40518 B15552.40;43999 B15552.13;44128 B15552.14;44432 B15552.15;44546 B15552.16;38984 B15552.53;41103 B15552.54;45220 B15552.55;45282 B15552.56;41342 B15552.25;41794 B15552.26;45512 B15552.27;45599 B15552.28;45654 B15552.45;45712 B15552.46;45916 B15552.47;46000 B15552.48;45867 B15552.29;46069 B15552.30;46122 B15552.31;46181 B15552.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13281 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-320807) 16777216, degreeTerms% "13281 1;13282 -1;30927 -1;32494 -1;43916 -1;44880 -1;33012 -1;35557 -1;44941 -1;45027 -1;38956 -1;41078 -1;45178 -1;45270 -1;41324 -1;41752 -1;45479 -1;45585 -1;38984 -1;41103 -1;45220 -1;45282 -1;41342 -1;41794 -1;45512 -1;45599 -1;45654 -1;45712 -1;45916 -1;46000 -1;45867 -1;46069 -1;46122 -1;46181 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13282 B15552.0;30927 B15552.57;32494 B15552.58;43916 B15552.59;44880 B15552.60;33012 B15552.17;35557 B15552.18;44941 B15552.19;45027 B15552.20;38956 B15552.41;41078 B15552.42;45178 B15552.43;45270 B15552.44;41324 B15552.21;41752 B15552.22;45479 B15552.23;45585 B15552.24;38984 B15552.53;41103 B15552.54;45220 B15552.55;45282 B15552.56;41342 B15552.25;41794 B15552.26;45512 B15552.27;45599 B15552.28;45654 B15552.45;45712 B15552.46;45916 B15552.47;46000 B15552.48;45867 B15552.29;46069 B15552.30;46122 B15552.31;46181 B15552.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13288 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2276231) 67108864, degreeTerms% "13288 1;13293 -1;22461 -1;23894 -1;25557 -1;33056 -1;28883 -2;33795 -2;35421 -2;39756 -2;38698 -1;40530 -1;44130 -1;44547 -1;32466 -1;44874 -1;35543 -1;45040 -1;41083 -2;45276 -2;41755 -2;45589 -2;45697 -1;46001 -1;46052 -1;46182 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13293 B15552.0;22461 B15552.61;23894 B15552.62;25557 B15552.2;33056 B15552.4;28883 B15552.34;33795 B15552.36;35421 B15552.6;39756 B15552.8;28883 B15552.50;33795 B15552.52;35421 B15552.10;39756 B15552.12;38698 B15552.38;40530 B15552.40;44130 B15552.14;44547 B15552.16;32466 B15552.58;44874 B15552.63;35543 B15552.18;45040 B15552.20;41083 B15552.64;45276 B15552.44;41755 B15552.22;45589 B15552.24;41083 B15552.65;45276 B15552.66;41755 B15552.26;45589 B15552.67;45697 B15552.46;46001 B15552.48;46052 B15552.30;46182 B15552.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13288 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-138889) 4194304, degreeTerms% "13288 1;13292 -1;23321 -1;23894 -1;31727 -1;33056 -1;31832 -2;33795 -2;39078 -2;39756 -2;39991 -1;40530 -1;44433 -1;44547 -1;43897 -1;44874 -1;44953 -1;45040 -1;45207 -2;45276 -2;45495 -2;45589 -2;45917 -1;46001 -1;46123 -1;46182 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13292 B15552.0;23321 B15552.68;23894 B15552.62;31727 B15552.3;33056 B15552.4;31832 B15552.35;33795 B15552.36;39078 B15552.7;39756 B15552.8;31832 B15552.51;33795 B15552.52;39078 B15552.11;39756 B15552.12;39991 B15552.39;40530 B15552.40;44433 B15552.15;44547 B15552.16;43897 B15552.59;44874 B15552.63;44953 B15552.19;45040 B15552.20;45207 B15552.43;45276 B15552.44;45495 B15552.23;45589 B15552.24;45207 B15552.55;45276 B15552.66;45495 B15552.27;45589 B15552.67;45917 B15552.47;46001 B15552.48;46123 B15552.31;46182 B15552.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13288 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2082137) 67108864, degreeTerms% "13288 1;13291 -1;24406 -1;25557 -1;31727 -1;33056 -1;32846 -2;35421 -2;39078 -2;39756 -2;44002 -1;44130 -1;44433 -1;44547 -1;32994 -1;35543 -1;44953 -1;45040 -1;41327 -2;41755 -2;45495 -2;45589 -2;45853 -1;46052 -1;46123 -1;46182 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13291 B15552.0;24406 B15552.1;25557 B15552.2;31727 B15552.3;33056 B15552.4;32846 B15552.5;35421 B15552.6;39078 B15552.7;39756 B15552.8;32846 B15552.9;35421 B15552.10;39078 B15552.11;39756 B15552.12;44002 B15552.13;44130 B15552.14;44433 B15552.15;44547 B15552.16;32994 B15552.17;35543 B15552.18;44953 B15552.19;45040 B15552.20;41327 B15552.21;41755 B15552.22;45495 B15552.23;45589 B15552.24;41327 B15552.25;41755 B15552.26;45495 B15552.27;45589 B15552.67;45853 B15552.29;46052 B15552.30;46123 B15552.31;46182 B15552.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13288 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1867431) 67108864, degreeTerms% "13288 1;13290 -1;26829 -1;28883 -1;31832 -1;33795 -1;32846 -1;35421 -1;39078 -1;39756 -1;38209 -1;38698 -1;39991 -1;40530 -1;44002 -1;44130 -1;44433 -1;44547 -1;38996 -1;41083 -1;45207 -1;45276 -1;41327 -1;41755 -1;45495 -1;45589 -1;45635 -1;45697 -1;45917 -1;46001 -1;45853 -1;46052 -1;46123 -1;46182 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13290 B15552.69;26829 B15552.33;28883 B15552.34;31832 B15552.35;33795 B15552.36;32846 B15552.5;35421 B15552.6;39078 B15552.7;39756 B15552.8;38209 B15552.37;38698 B15552.38;39991 B15552.39;40530 B15552.40;44002 B15552.13;44130 B15552.14;44433 B15552.15;44547 B15552.16;38996 B15552.41;41083 B15552.64;45207 B15552.43;45276 B15552.44;41327 B15552.21;41755 B15552.22;45495 B15552.23;45589 B15552.24;45635 B15552.45;45697 B15552.46;45917 B15552.47;46001 B15552.48;45853 B15552.29;46052 B15552.30;46123 B15552.31;46182 B15552.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1867431) 67108864, degreeTerms% "13288 1;13290 -1;26829 -1;28883 -1;31832 -1;33795 -1;32846 -1;35421 -1;39078 -1;39756 -1;38209 -1;38698 -1;39991 -1;40530 -1;44002 -1;44130 -1;44433 -1;44547 -1;38996 -1;41083 -1;45207 -1;45276 -1;41327 -1;41755 -1;45495 -1;45589 -1;45635 -1;45697 -1;45917 -1;46001 -1;45853 -1;46052 -1;46123 -1;46182 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13288 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1967641) 67108864, degreeTerms% "13288 1;13289 -1;30891 -1;32466 -1;43897 -1;44874 -1;32994 -1;35543 -1;44953 -1;45040 -1;38996 -2;41083 -2;45207 -2;45276 -2;41327 -2;41755 -2;45495 -2;45589 -2;45635 -1;45697 -1;45917 -1;46001 -1;45853 -1;46052 -1;46123 -1;46182 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13289 B15552.0;30891 B15552.57;32466 B15552.58;43897 B15552.59;44874 B15552.63;32994 B15552.17;35543 B15552.18;44953 B15552.19;45040 B15552.20;38996 B15552.41;41083 B15552.64;45207 B15552.43;45276 B15552.44;41327 B15552.21;41755 B15552.22;45495 B15552.23;45589 B15552.24;38996 B15552.53;41083 B15552.65;45207 B15552.55;45276 B15552.66;41327 B15552.25;41755 B15552.26;45495 B15552.27;45589 B15552.67;45635 B15552.45;45697 B15552.46;45917 B15552.47;46001 B15552.48;45853 B15552.29;46052 B15552.30;46123 B15552.31;46182 B15552.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13294 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-626497) 67108864, degreeTerms% "13294 1;13299 -1;22463 -1;23896 -1;25559 -1;33057 -1;28888 -2;33796 -2;35424 -2;39757 -2;38699 -1;40531 -1;44131 -1;44548 -1;32474 -1;44878 -1;35547 -1;45042 -1;41087 -2;45279 -2;41761 -2;45593 -2;45701 -1;46005 -1;46057 -1;46184 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13299 B15552.0;22463 B15552.61;23896 B15552.62;25559 B15552.2;33057 B15552.4;28888 B15552.34;33796 B15552.36;35424 B15552.6;39757 B15552.8;28888 B15552.50;33796 B15552.52;35424 B15552.10;39757 B15552.12;38699 B15552.38;40531 B15552.40;44131 B15552.14;44548 B15552.16;32474 B15552.58;44878 B15552.63;35547 B15552.18;45042 B15552.20;41087 B15552.64;45279 B15552.70;41761 B15552.22;45593 B15552.24;41087 B15552.65;45279 B15552.71;41761 B15552.26;45593 B15552.67;45701 B15552.46;46005 B15552.48;46057 B15552.30;46184 B15552.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13294 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-595203) 67108864, degreeTerms% "13294 1;13298 -1;23294 -1;23896 -1;31706 -1;33057 -1;31787 -2;33796 -2;39079 -2;39757 -2;39958 -1;40531 -1;44434 -1;44548 -1;43884 -1;44878 -1;44948 -1;45042 -1;45212 -2;45279 -2;45499 -2;45593 -2;45921 -1;46005 -1;46125 -1;46184 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13298 B15552.0;23294 B15552.68;23896 B15552.62;31706 B15552.72;33057 B15552.4;31787 B15552.35;33796 B15552.36;39079 B15552.7;39757 B15552.8;31787 B15552.51;33796 B15552.52;39079 B15552.11;39757 B15552.12;39958 B15552.39;40531 B15552.40;44434 B15552.15;44548 B15552.16;43884 B15552.59;44878 B15552.63;44948 B15552.73;45042 B15552.20;45212 B15552.43;45279 B15552.70;45499 B15552.23;45593 B15552.24;45212 B15552.55;45279 B15552.71;45499 B15552.27;45593 B15552.67;45921 B15552.47;46005 B15552.48;46125 B15552.31;46184 B15552.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13294 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-132661) 33554432, degreeTerms% "13294 1;13297 -1;24378 -1;25559 -1;31706 -1;33057 -1;32804 -2;35424 -2;39079 -2;39757 -2;44003 -1;44131 -1;44434 -1;44548 -1;32981 -1;35547 -1;44948 -1;45042 -1;41303 -2;41761 -2;45499 -2;45593 -2;45846 -1;46057 -1;46125 -1;46184 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13297 B15552.0;24378 B15552.1;25559 B15552.2;31706 B15552.72;33057 B15552.4;32804 B15552.5;35424 B15552.6;39079 B15552.7;39757 B15552.8;32804 B15552.9;35424 B15552.10;39079 B15552.11;39757 B15552.12;44003 B15552.13;44131 B15552.14;44434 B15552.15;44548 B15552.16;32981 B15552.17;35547 B15552.18;44948 B15552.73;45042 B15552.20;41303 B15552.21;41761 B15552.22;45499 B15552.23;45593 B15552.24;41303 B15552.25;41761 B15552.26;45499 B15552.27;45593 B15552.67;45846 B15552.29;46057 B15552.30;46125 B15552.31;46184 B15552.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13294 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1865283) 67108864, degreeTerms% "13294 1;13296 -1;26830 -1;28888 -1;31787 -1;33796 -1;32804 -1;35424 -1;39079 -1;39757 -1;38210 -1;38699 -1;39958 -1;40531 -1;44003 -1;44131 -1;44434 -1;44548 -1;39002 -1;41087 -1;45212 -1;45279 -1;41303 -1;41761 -1;45499 -1;45593 -1;45639 -1;45701 -1;45921 -1;46005 -1;45846 -1;46057 -1;46125 -1;46184 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13296 B15552.69;26830 B15552.33;28888 B15552.34;31787 B15552.35;33796 B15552.36;32804 B15552.5;35424 B15552.6;39079 B15552.7;39757 B15552.8;38210 B15552.37;38699 B15552.38;39958 B15552.39;40531 B15552.40;44003 B15552.13;44131 B15552.14;44434 B15552.15;44548 B15552.16;39002 B15552.41;41087 B15552.64;45212 B15552.43;45279 B15552.70;41303 B15552.21;41761 B15552.22;45499 B15552.23;45593 B15552.24;45639 B15552.45;45701 B15552.46;45921 B15552.47;46005 B15552.48;45846 B15552.29;46057 B15552.30;46125 B15552.31;46184 B15552.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1865283) 67108864, degreeTerms% "13294 1;13296 -1;26830 -1;28888 -1;31787 -1;33796 -1;32804 -1;35424 -1;39079 -1;39757 -1;38210 -1;38699 -1;39958 -1;40531 -1;44003 -1;44131 -1;44434 -1;44548 -1;39002 -1;41087 -1;45212 -1;45279 -1;41303 -1;41761 -1;45499 -1;45593 -1;45639 -1;45701 -1;45921 -1;46005 -1;45846 -1;46057 -1;46125 -1;46184 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13294 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-910331) 67108864, degreeTerms% "13294 1;13295 -1;30898 -1;32474 -1;43884 -1;44878 -1;32981 -1;35547 -1;44948 -1;45042 -1;39002 -2;41087 -2;45212 -2;45279 -2;41303 -2;41761 -2;45499 -2;45593 -2;45639 -1;45701 -1;45921 -1;46005 -1;45846 -1;46057 -1;46125 -1;46184 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13295 B15552.0;30898 B15552.57;32474 B15552.58;43884 B15552.59;44878 B15552.63;32981 B15552.17;35547 B15552.18;44948 B15552.73;45042 B15552.20;39002 B15552.41;41087 B15552.64;45212 B15552.43;45279 B15552.70;41303 B15552.21;41761 B15552.22;45499 B15552.23;45593 B15552.24;39002 B15552.53;41087 B15552.65;45212 B15552.55;45279 B15552.71;41303 B15552.25;41761 B15552.26;45499 B15552.27;45593 B15552.67;45639 B15552.45;45701 B15552.46;45921 B15552.47;46005 B15552.48;45846 B15552.29;46057 B15552.30;46125 B15552.31;46184 B15552.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15552
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15568

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13300 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-132715) 67108864, degreeTerms% "13300 1;13305 -1;22464 -1;23897 -1;25562 -1;33059 -1;28889 -2;33798 -2;35427 -2;39759 -2;38700 -1;40532 -1;44132 -1;44549 -1;32471 -1;44877 -1;35548 -1;45045 -1;41089 -2;45282 -2;41766 -2;45599 -2;45703 -1;46006 -1;46059 -1;46185 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13305 B15552.0;22464 B15552.61;23897 B15552.62;25562 B15552.2;33059 B15552.4;28889 B15552.34;33798 B15552.36;35427 B15552.6;39759 B15552.8;28889 B15552.50;33798 B15552.52;35427 B15552.10;39759 B15552.12;38700 B15552.38;40532 B15552.40;44132 B15552.14;44549 B15552.16;32471 B15552.58;44877 B15552.63;35548 B15552.18;45045 B15552.20;41089 B15552.42;45282 B15552.44;41766 B15552.22;45599 B15552.24;41089 B15552.54;45282 B15552.66;41766 B15552.26;45599 B15552.67;45703 B15552.46;46006 B15552.48;46059 B15552.30;46185 B15552.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13300 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-168403) 33554432, degreeTerms% "13300 1;13304 -1;23301 -1;23897 -1;31714 -1;33059 -1;31806 -2;33798 -2;39081 -2;39759 -2;39973 -1;40532 -1;44436 -1;44549 -1;43867 -1;44877 -1;44957 -1;45045 -1;45215 -2;45282 -2;45505 -2;45599 -2;45922 -1;46006 -1;46126 -1;46185 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13304 B15552.0;23301 B15552.68;23897 B15552.62;31714 B15552.72;33059 B15552.4;31806 B15552.35;33798 B15552.36;39081 B15552.7;39759 B15552.8;31806 B15552.51;33798 B15552.52;39081 B15552.11;39759 B15552.12;39973 B15552.39;40532 B15552.40;44436 B15552.15;44549 B15552.16;43867 B15552.59;44877 B15552.63;44957 B15552.19;45045 B15552.20;45215 B15552.43;45282 B15552.44;45505 B15552.23;45599 B15552.24;45215 B15552.55;45282 B15552.66;45505 B15552.27;45599 B15552.67;45922 B15552.47;46006 B15552.48;46126 B15552.31;46185 B15552.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13300 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-312973) 67108864, degreeTerms% "13300 1;13303 -1;24407 -1;25562 -1;31714 -1;33059 -1;32848 -2;35427 -2;39081 -2;39759 -2;44004 -1;44132 -1;44436 -1;44549 -1;32995 -1;35548 -1;44957 -1;45045 -1;41333 -2;41766 -2;45505 -2;45599 -2;45857 -1;46059 -1;46126 -1;46185 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13303 B15552.0;24407 B15552.1;25562 B15552.2;31714 B15552.72;33059 B15552.4;32848 B15552.5;35427 B15552.6;39081 B15552.7;39759 B15552.8;32848 B15552.9;35427 B15552.10;39081 B15552.11;39759 B15552.12;44004 B15552.13;44132 B15552.14;44436 B15552.15;44549 B15552.16;32995 B15552.17;35548 B15552.18;44957 B15552.19;45045 B15552.20;41333 B15552.21;41766 B15552.22;45505 B15552.23;45599 B15552.24;41333 B15552.25;41766 B15552.26;45505 B15552.27;45599 B15552.67;45857 B15552.29;46059 B15552.30;46126 B15552.31;46185 B15552.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13300 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-331871) 67108864, degreeTerms% "13300 1;13302 -1;26831 -1;28889 -1;31806 -1;33798 -1;32848 -1;35427 -1;39081 -1;39759 -1;38211 -1;38700 -1;39973 -1;40532 -1;44004 -1;44132 -1;44436 -1;44549 -1;38997 -1;41089 -1;45215 -1;45282 -1;41333 -1;41766 -1;45505 -1;45599 -1;45641 -1;45703 -1;45922 -1;46006 -1;45857 -1;46059 -1;46126 -1;46185 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13302 B15552.69;26831 B15552.33;28889 B15552.34;31806 B15552.35;33798 B15552.36;32848 B15552.5;35427 B15552.6;39081 B15552.7;39759 B15552.8;38211 B15552.37;38700 B15552.38;39973 B15552.39;40532 B15552.40;44004 B15552.13;44132 B15552.14;44436 B15552.15;44549 B15552.16;38997 B15552.41;41089 B15552.42;45215 B15552.43;45282 B15552.44;41333 B15552.21;41766 B15552.22;45505 B15552.23;45599 B15552.24;45641 B15552.45;45703 B15552.46;45922 B15552.47;46006 B15552.48;45857 B15552.29;46059 B15552.30;46126 B15552.31;46185 B15552.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-331871) 67108864, degreeTerms% "13300 1;13302 -1;26831 -1;28889 -1;31806 -1;33798 -1;32848 -1;35427 -1;39081 -1;39759 -1;38211 -1;38700 -1;39973 -1;40532 -1;44004 -1;44132 -1;44436 -1;44549 -1;38997 -1;41089 -1;45215 -1;45282 -1;41333 -1;41766 -1;45505 -1;45599 -1;45641 -1;45703 -1;45922 -1;46006 -1;45857 -1;46059 -1;46126 -1;46185 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13300 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-395827) 67108864, degreeTerms% "13300 1;13301 -1;30892 -1;32471 -1;43867 -1;44877 -1;32995 -1;35548 -1;44957 -1;45045 -1;38997 -2;41089 -2;45215 -2;45282 -2;41333 -2;41766 -2;45505 -2;45599 -2;45641 -1;45703 -1;45922 -1;46006 -1;45857 -1;46059 -1;46126 -1;46185 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13301 B15552.0;30892 B15552.57;32471 B15552.58;43867 B15552.59;44877 B15552.63;32995 B15552.17;35548 B15552.18;44957 B15552.19;45045 B15552.20;38997 B15552.41;41089 B15552.42;45215 B15552.43;45282 B15552.44;41333 B15552.21;41766 B15552.22;45505 B15552.23;45599 B15552.24;38997 B15552.53;41089 B15552.54;45215 B15552.55;45282 B15552.66;41333 B15552.25;41766 B15552.26;45505 B15552.27;45599 B15552.67;45641 B15552.45;45703 B15552.46;45922 B15552.47;46006 B15552.48;45857 B15552.29;46059 B15552.30;46126 B15552.31;46185 B15552.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13306 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-738165) 33554432, degreeTerms% "13306 1;13312 -1;22465 -1;23899 -1;25560 -1;33060 -1;28885 -1;33799 -1;35423 -1;39760 -1;28890 -1;33802 -1;35425 -1;39762 -1;38702 -1;40534 -1;44133 -1;44551 -1;32473 -1;44881 -1;35546 -1;45041 -1;41086 -1;45278 -1;41759 -1;45591 -1;41088 -1;45280 -1;41762 -1;45594 -1;45700 -1;46007 -1;46056 -1;46186 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13312 B15552.0;22465 B15552.61;23899 B15552.62;25560 B15552.2;33060 B15552.4;28885 B15552.34;33799 B15552.36;35423 B15552.6;39760 B15552.8;28890 B15552.50;33802 B15552.52;35425 B15552.10;39762 B15552.12;38702 B15552.38;40534 B15552.40;44133 B15552.14;44551 B15552.16;32473 B15552.58;44881 B15552.63;35546 B15552.18;45041 B15552.20;41086 B15552.64;45278 B15552.44;41759 B15552.22;45591 B15552.24;41088 B15552.65;45280 B15552.71;41762 B15552.26;45594 B15552.67;45700 B15552.46;46007 B15552.48;46056 B15552.30;46186 B15552.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13306 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-119215) 8388608, degreeTerms% "13306 1;13311 -1;23322 -1;23899 -1;31725 -1;33060 -1;31833 -1;33799 -1;39082 -1;39760 -1;31836 -1;33802 -1;39084 -1;39762 -1;39993 -1;40534 -1;44438 -1;44551 -1;43901 -1;44881 -1;44939 -1;45041 -1;45209 -1;45278 -1;45497 -1;45591 -1;45213 -1;45280 -1;45500 -1;45594 -1;45923 -1;46007 -1;46127 -1;46186 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13311 B15552.0;23322 B15552.68;23899 B15552.62;31725 B15552.72;33060 B15552.4;31833 B15552.35;33799 B15552.36;39082 B15552.7;39760 B15552.8;31836 B15552.51;33802 B15552.52;39084 B15552.11;39762 B15552.12;39993 B15552.39;40534 B15552.40;44438 B15552.15;44551 B15552.16;43901 B15552.59;44881 B15552.63;44939 B15552.73;45041 B15552.20;45209 B15552.43;45278 B15552.44;45497 B15552.23;45591 B15552.24;45213 B15552.55;45280 B15552.71;45500 B15552.27;45594 B15552.67;45923 B15552.47;46007 B15552.48;46127 B15552.31;46186 B15552.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13306 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1017363) 67108864, degreeTerms% "13306 1;13310 -1;24387 -1;25560 -1;31725 -1;33060 -1;32783 -1;35423 -1;39082 -1;39760 -1;32813 -1;35425 -1;39084 -1;39762 -1;44005 -1;44133 -1;44438 -1;44551 -1;32972 -1;35546 -1;44939 -1;45041 -1;41282 -1;41759 -1;45497 -1;45591 -1;41312 -1;41762 -1;45500 -1;45594 -1;45836 -1;46056 -1;46127 -1;46186 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13310 B15552.0;24387 B15552.1;25560 B15552.2;31725 B15552.72;33060 B15552.4;32783 B15552.5;35423 B15552.6;39082 B15552.7;39760 B15552.8;32813 B15552.9;35425 B15552.10;39084 B15552.11;39762 B15552.12;44005 B15552.13;44133 B15552.14;44438 B15552.15;44551 B15552.16;32972 B15552.17;35546 B15552.18;44939 B15552.73;45041 B15552.20;41282 B15552.21;41759 B15552.22;45497 B15552.23;45591 B15552.24;41312 B15552.25;41762 B15552.26;45500 B15552.27;45594 B15552.67;45836 B15552.29;46056 B15552.30;46127 B15552.31;46186 B15552.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13306 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-128765) 16777216, degreeTerms% "13306 1;13309 -1;26790 -1;28885 -1;31833 -1;33799 -1;32783 -1;35423 -1;39082 -1;39760 -1;38213 -1;38702 -1;39993 -1;40534 -1;44005 -1;44133 -1;44438 -1;44551 -1;38969 -1;41086 -1;45209 -1;45278 -1;41282 -1;41759 -1;45497 -1;45591 -1;45638 -1;45700 -1;45923 -1;46007 -1;45836 -1;46056 -1;46127 -1;46186 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13309 B15552.0;26790 B15552.33;28885 B15552.34;31833 B15552.35;33799 B15552.36;32783 B15552.5;35423 B15552.6;39082 B15552.7;39760 B15552.8;38213 B15552.37;38702 B15552.38;39993 B15552.39;40534 B15552.40;44005 B15552.13;44133 B15552.14;44438 B15552.15;44551 B15552.16;38969 B15552.41;41086 B15552.64;45209 B15552.43;45278 B15552.44;41282 B15552.21;41759 B15552.22;45497 B15552.23;45591 B15552.24;45638 B15552.45;45700 B15552.46;45923 B15552.47;46007 B15552.48;45836 B15552.29;46056 B15552.30;46127 B15552.31;46186 B15552.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13306 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-746867) 67108864, degreeTerms% "13306 1;13308 -1;26832 -1;28890 -1;31836 -1;33802 -1;32813 -1;35425 -1;39084 -1;39762 -1;38213 -1;38702 -1;39993 -1;40534 -1;44005 -1;44133 -1;44438 -1;44551 -1;39003 -1;41088 -1;45213 -1;45280 -1;41312 -1;41762 -1;45500 -1;45594 -1;45638 -1;45700 -1;45923 -1;46007 -1;45836 -1;46056 -1;46127 -1;46186 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13308 B15552.0;26832 B15552.49;28890 B15552.50;31836 B15552.51;33802 B15552.52;32813 B15552.9;35425 B15552.10;39084 B15552.11;39762 B15552.12;38213 B15552.37;38702 B15552.38;39993 B15552.39;40534 B15552.40;44005 B15552.13;44133 B15552.14;44438 B15552.15;44551 B15552.16;39003 B15552.53;41088 B15552.65;45213 B15552.55;45280 B15552.71;41312 B15552.25;41762 B15552.26;45500 B15552.27;45594 B15552.67;45638 B15552.45;45700 B15552.46;45923 B15552.47;46007 B15552.48;45836 B15552.29;46056 B15552.30;46127 B15552.31;46186 B15552.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13306 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-244841) 16777216, degreeTerms% "13306 1;13307 -1;30897 -1;32473 -1;43901 -1;44881 -1;32972 -1;35546 -1;44939 -1;45041 -1;38969 -1;41086 -1;45209 -1;45278 -1;41282 -1;41759 -1;45497 -1;45591 -1;39003 -1;41088 -1;45213 -1;45280 -1;41312 -1;41762 -1;45500 -1;45594 -1;45638 -1;45700 -1;45923 -1;46007 -1;45836 -1;46056 -1;46127 -1;46186 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13307 B15552.0;30897 B15552.57;32473 B15552.58;43901 B15552.59;44881 B15552.63;32972 B15552.17;35546 B15552.18;44939 B15552.73;45041 B15552.20;38969 B15552.41;41086 B15552.64;45209 B15552.43;45278 B15552.44;41282 B15552.21;41759 B15552.22;45497 B15552.23;45591 B15552.24;39003 B15552.53;41088 B15552.65;45213 B15552.55;45280 B15552.71;41312 B15552.25;41762 B15552.26;45500 B15552.27;45594 B15552.67;45638 B15552.45;45700 B15552.46;45923 B15552.47;46007 B15552.48;45836 B15552.29;46056 B15552.30;46127 B15552.31;46186 B15552.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13313 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-41113) 4194304, degreeTerms% "13313 1;13318 -1;22466 -1;23900 -1;25563 -1;33062 -1;28886 -2;33800 -2;35426 -2;39764 -2;38701 -1;40533 -1;44134 -1;44552 -1;32475 -1;44882 -1;35549 -1;45043 -1;41088 -2;45280 -2;41764 -2;45596 -2;45705 -1;46008 -1;46061 -1;46187 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13318 B15552.0;22466 B15552.61;23900 B15552.62;25563 B15552.2;33062 B15552.4;28886 B15552.34;33800 B15552.36;35426 B15552.6;39764 B15552.8;28886 B15552.50;33800 B15552.52;35426 B15552.10;39764 B15552.12;38701 B15552.38;40533 B15552.40;44134 B15552.14;44552 B15552.16;32475 B15552.58;44882 B15552.63;35549 B15552.18;45043 B15552.20;41088 B15552.42;45280 B15552.44;41764 B15552.22;45596 B15552.24;41088 B15552.54;45280 B15552.66;41764 B15552.26;45596 B15552.67;45705 B15552.46;46008 B15552.48;46061 B15552.30;46187 B15552.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13313 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-249675) 33554432, degreeTerms% "13313 1;13317 -1;23323 -1;23900 -1;31729 -1;33062 -1;31834 -2;33800 -2;39086 -2;39764 -2;39992 -1;40533 -1;44440 -1;44552 -1;43902 -1;44882 -1;44955 -1;45043 -1;45211 -2;45280 -2;45502 -2;45596 -2;45924 -1;46008 -1;46128 -1;46187 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13317 B15552.0;23323 B15552.68;23900 B15552.62;31729 B15552.3;33062 B15552.4;31834 B15552.35;33800 B15552.36;39086 B15552.7;39764 B15552.8;31834 B15552.51;33800 B15552.52;39086 B15552.11;39764 B15552.12;39992 B15552.39;40533 B15552.40;44440 B15552.15;44552 B15552.16;43902 B15552.59;44882 B15552.63;44955 B15552.19;45043 B15552.20;45211 B15552.43;45280 B15552.44;45502 B15552.23;45596 B15552.24;45211 B15552.55;45280 B15552.66;45502 B15552.27;45596 B15552.67;45924 B15552.47;46008 B15552.48;46128 B15552.31;46187 B15552.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13313 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-347667) 67108864, degreeTerms% "13313 1;13316 -1;24408 -1;25563 -1;31729 -1;33062 -1;32834 -2;35426 -2;39086 -2;39764 -2;44007 -1;44134 -1;44440 -1;44552 -1;32999 -1;35549 -1;44955 -1;45043 -1;41331 -2;41764 -2;45502 -2;45596 -2;45859 -1;46061 -1;46128 -1;46187 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13316 B15552.0;24408 B15552.1;25563 B15552.2;31729 B15552.3;33062 B15552.4;32834 B15552.5;35426 B15552.6;39086 B15552.7;39764 B15552.8;32834 B15552.9;35426 B15552.10;39086 B15552.11;39764 B15552.12;44007 B15552.13;44134 B15552.14;44440 B15552.15;44552 B15552.16;32999 B15552.17;35549 B15552.18;44955 B15552.19;45043 B15552.20;41331 B15552.21;41764 B15552.22;45502 B15552.23;45596 B15552.24;41331 B15552.25;41764 B15552.26;45502 B15552.27;45596 B15552.67;45859 B15552.29;46061 B15552.30;46128 B15552.31;46187 B15552.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13313 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-439365) 67108864, degreeTerms% "13313 1;13315 -1;26799 -1;28886 -1;31834 -1;33800 -1;32834 -1;35426 -1;39086 -1;39764 -1;38212 -1;38701 -1;39992 -1;40533 -1;44007 -1;44134 -1;44440 -1;44552 -1;38979 -1;41088 -1;45211 -1;45280 -1;41331 -1;41764 -1;45502 -1;45596 -1;45643 -1;45705 -1;45924 -1;46008 -1;45859 -1;46061 -1;46128 -1;46187 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13315 B15552.69;26799 B15552.33;28886 B15552.34;31834 B15552.35;33800 B15552.36;32834 B15552.5;35426 B15552.6;39086 B15552.7;39764 B15552.8;38212 B15552.37;38701 B15552.38;39992 B15552.39;40533 B15552.40;44007 B15552.13;44134 B15552.14;44440 B15552.15;44552 B15552.16;38979 B15552.41;41088 B15552.42;45211 B15552.43;45280 B15552.44;41331 B15552.21;41764 B15552.22;45502 B15552.23;45596 B15552.24;45643 B15552.45;45705 B15552.46;45924 B15552.47;46008 B15552.48;45859 B15552.29;46061 B15552.30;46128 B15552.31;46187 B15552.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15568
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15584

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13313 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-439365) 67108864, degreeTerms% "13313 1;13315 -1;26799 -1;28886 -1;31834 -1;33800 -1;32834 -1;35426 -1;39086 -1;39764 -1;38212 -1;38701 -1;39992 -1;40533 -1;44007 -1;44134 -1;44440 -1;44552 -1;38979 -1;41088 -1;45211 -1;45280 -1;41331 -1;41764 -1;45502 -1;45596 -1;45643 -1;45705 -1;45924 -1;46008 -1;45859 -1;46061 -1;46128 -1;46187 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13315 B15552.69;26799 B15552.33;28886 B15552.34;31834 B15552.35;33800 B15552.36;32834 B15552.5;35426 B15552.6;39086 B15552.7;39764 B15552.8;38212 B15552.37;38701 B15552.38;39992 B15552.39;40533 B15552.40;44007 B15552.13;44134 B15552.14;44440 B15552.15;44552 B15552.16;38979 B15552.41;41088 B15552.42;45211 B15552.43;45280 B15552.44;41331 B15552.21;41764 B15552.22;45502 B15552.23;45596 B15552.24;45643 B15552.45;45705 B15552.46;45924 B15552.47;46008 B15552.48;45859 B15552.29;46061 B15552.30;46128 B15552.31;46187 B15552.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13313 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-18775) 4194304, degreeTerms% "13313 1;13314 -1;30899 -1;32475 -1;43902 -1;44882 -1;32999 -1;35549 -1;44955 -1;45043 -1;38979 -2;41088 -2;45211 -2;45280 -2;41331 -2;41764 -2;45502 -2;45596 -2;45643 -1;45705 -1;45924 -1;46008 -1;45859 -1;46061 -1;46128 -1;46187 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13314 B15552.0;30899 B15552.57;32475 B15552.58;43902 B15552.59;44882 B15552.63;32999 B15552.17;35549 B15552.18;44955 B15552.19;45043 B15552.20;38979 B15552.41;41088 B15552.42;45211 B15552.43;45280 B15552.44;41331 B15552.21;41764 B15552.22;45502 B15552.23;45596 B15552.24;38979 B15552.53;41088 B15552.54;45211 B15552.55;45280 B15552.66;41331 B15552.25;41764 B15552.26;45502 B15552.27;45596 B15552.67;45643 B15552.45;45705 B15552.46;45924 B15552.47;46008 B15552.48;45859 B15552.29;46061 B15552.30;46128 B15552.31;46187 B15552.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13319 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1539867) 67108864, degreeTerms% "13319 1;13324 -1;22472 -1;23901 -1;25570 -1;33063 -1;28913 -2;33803 -2;35442 -2;39765 -2;38704 -1;40535 -1;44135 -1;44553 -1;32521 -1;44889 -1;35571 -1;45052 -1;41109 -2;45288 -2;41812 -2;45613 -2;45721 -1;46029 -1;46083 -1;46188 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13324 B15552.0;22472 B15552.61;23901 B15552.62;25570 B15552.2;33063 B15552.4;28913 B15552.34;33803 B15552.36;35442 B15552.6;39765 B15552.8;28913 B15552.50;33803 B15552.52;35442 B15552.10;39765 B15552.12;38704 B15552.38;40535 B15552.40;44135 B15552.14;44553 B15552.16;32521 B15552.58;44889 B15552.63;35571 B15552.18;45052 B15552.20;41109 B15552.64;45288 B15552.70;41812 B15552.22;45613 B15552.24;41109 B15552.65;45288 B15552.71;41812 B15552.26;45613 B15552.67;45721 B15552.46;46029 B15552.48;46083 B15552.30;46188 B15552.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13319 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1294653) 67108864, degreeTerms% "13319 1;13323 -1;23289 -1;23901 -1;31698 -1;33063 -1;31781 -2;33803 -2;39087 -2;39765 -2;39953 -1;40535 -1;44441 -1;44553 -1;43882 -1;44889 -1;44945 -1;45052 -1;45247 -2;45288 -2;45533 -2;45613 -2;45945 -1;46029 -1;46129 -1;46188 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13323 B15552.0;23289 B15552.68;23901 B15552.62;31698 B15552.72;33063 B15552.4;31781 B15552.35;33803 B15552.36;39087 B15552.7;39765 B15552.8;31781 B15552.51;33803 B15552.52;39087 B15552.11;39765 B15552.12;39953 B15552.39;40535 B15552.40;44441 B15552.15;44553 B15552.16;43882 B15552.59;44889 B15552.63;44945 B15552.73;45052 B15552.20;45247 B15552.43;45288 B15552.70;45533 B15552.23;45613 B15552.24;45247 B15552.55;45288 B15552.71;45533 B15552.27;45613 B15552.67;45945 B15552.47;46029 B15552.48;46129 B15552.31;46188 B15552.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13319 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1299207) 67108864, degreeTerms% "13319 1;13322 -1;24373 -1;25570 -1;31698 -1;33063 -1;32797 -2;35442 -2;39087 -2;39765 -2;44009 -1;44135 -1;44441 -1;44553 -1;32979 -1;35571 -1;44945 -1;45052 -1;41300 -2;41812 -2;45533 -2;45613 -2;45845 -1;46083 -1;46129 -1;46188 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13322 B15552.0;24373 B15552.1;25570 B15552.2;31698 B15552.72;33063 B15552.4;32797 B15552.5;35442 B15552.6;39087 B15552.7;39765 B15552.8;32797 B15552.9;35442 B15552.10;39087 B15552.11;39765 B15552.12;44009 B15552.13;44135 B15552.14;44441 B15552.15;44553 B15552.16;32979 B15552.17;35571 B15552.18;44945 B15552.73;45052 B15552.20;41300 B15552.21;41812 B15552.22;45533 B15552.23;45613 B15552.24;41300 B15552.25;41812 B15552.26;45533 B15552.27;45613 B15552.67;45845 B15552.29;46083 B15552.30;46129 B15552.31;46188 B15552.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13319 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-905053) 67108864, degreeTerms% "13319 1;13321 -1;26833 -1;28913 -1;31781 -1;33803 -1;32797 -1;35442 -1;39087 -1;39765 -1;38215 -1;38704 -1;39953 -1;40535 -1;44009 -1;44135 -1;44441 -1;44553 -1;39029 -1;41109 -1;45247 -1;45288 -1;41300 -1;41812 -1;45533 -1;45613 -1;45670 -1;45721 -1;45945 -1;46029 -1;45845 -1;46083 -1;46129 -1;46188 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13321 B15552.69;26833 B15552.33;28913 B15552.34;31781 B15552.35;33803 B15552.36;32797 B15552.5;35442 B15552.6;39087 B15552.7;39765 B15552.8;38215 B15552.37;38704 B15552.38;39953 B15552.39;40535 B15552.40;44009 B15552.13;44135 B15552.14;44441 B15552.15;44553 B15552.16;39029 B15552.41;41109 B15552.64;45247 B15552.43;45288 B15552.70;41300 B15552.21;41812 B15552.22;45533 B15552.23;45613 B15552.24;45670 B15552.45;45721 B15552.46;45945 B15552.47;46029 B15552.48;45845 B15552.29;46083 B15552.30;46129 B15552.31;46188 B15552.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-905053) 67108864, degreeTerms% "13319 1;13321 -1;26833 -1;28913 -1;31781 -1;33803 -1;32797 -1;35442 -1;39087 -1;39765 -1;38215 -1;38704 -1;39953 -1;40535 -1;44009 -1;44135 -1;44441 -1;44553 -1;39029 -1;41109 -1;45247 -1;45288 -1;41300 -1;41812 -1;45533 -1;45613 -1;45670 -1;45721 -1;45945 -1;46029 -1;45845 -1;46083 -1;46129 -1;46188 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13319 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1250123) 67108864, degreeTerms% "13319 1;13320 -1;30936 -1;32521 -1;43882 -1;44889 -1;32979 -1;35571 -1;44945 -1;45052 -1;39029 -2;41109 -2;45247 -2;45288 -2;41300 -2;41812 -2;45533 -2;45613 -2;45670 -1;45721 -1;45945 -1;46029 -1;45845 -1;46083 -1;46129 -1;46188 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13320 B15552.0;30936 B15552.57;32521 B15552.58;43882 B15552.59;44889 B15552.63;32979 B15552.17;35571 B15552.18;44945 B15552.73;45052 B15552.20;39029 B15552.41;41109 B15552.64;45247 B15552.43;45288 B15552.70;41300 B15552.21;41812 B15552.22;45533 B15552.23;45613 B15552.24;39029 B15552.53;41109 B15552.65;45247 B15552.55;45288 B15552.71;41300 B15552.25;41812 B15552.26;45533 B15552.27;45613 B15552.67;45670 B15552.45;45721 B15552.46;45945 B15552.47;46029 B15552.48;45845 B15552.29;46083 B15552.30;46129 B15552.31;46188 B15552.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13325 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-790903) 67108864, degreeTerms% "13325 1;13330 -1;22473 -1;23902 -1;25573 -1;33065 -1;28914 -2;33805 -2;35445 -2;39767 -2;38705 -1;40537 -1;44136 -1;44555 -1;32511 -1;44884 -1;35573 -1;45056 -1;41114 -2;45289 -2;41817 -2;45618 -2;45723 -1;46030 -1;46085 -1;46189 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13330 B15552.0;22473 B15552.61;23902 B15552.62;25573 B15552.2;33065 B15552.4;28914 B15552.34;33805 B15552.36;35445 B15552.6;39767 B15552.8;28914 B15552.50;33805 B15552.52;35445 B15552.10;39767 B15552.12;38705 B15552.38;40537 B15552.40;44136 B15552.14;44555 B15552.16;32511 B15552.58;44884 B15552.63;35573 B15552.18;45056 B15552.20;41114 B15552.64;45289 B15552.74;41817 B15552.22;45618 B15552.24;41114 B15552.65;45289 B15552.56;41817 B15552.26;45618 B15552.67;45723 B15552.46;46030 B15552.48;46085 B15552.30;46189 B15552.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13325 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-347677) 33554432, degreeTerms% "13325 1;13329 -1;23290 -1;23902 -1;31700 -1;33065 -1;31783 -2;33805 -2;39089 -2;39767 -2;39955 -1;40537 -1;44443 -1;44555 -1;43865 -1;44884 -1;44950 -1;45056 -1;45250 -2;45289 -2;45539 -2;45618 -2;45946 -1;46030 -1;46130 -1;46189 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13329 B15552.0;23290 B15552.68;23902 B15552.62;31700 B15552.72;33065 B15552.4;31783 B15552.35;33805 B15552.36;39089 B15552.7;39767 B15552.8;31783 B15552.51;33805 B15552.52;39089 B15552.11;39767 B15552.12;39955 B15552.39;40537 B15552.40;44443 B15552.15;44555 B15552.16;43865 B15552.59;44884 B15552.63;44950 B15552.73;45056 B15552.20;45250 B15552.43;45289 B15552.74;45539 B15552.23;45618 B15552.24;45250 B15552.55;45289 B15552.56;45539 B15552.27;45618 B15552.67;45946 B15552.47;46030 B15552.48;46130 B15552.31;46189 B15552.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13325 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1591639) 67108864, degreeTerms% "13325 1;13328 -1;24379 -1;25573 -1;31700 -1;33065 -1;32806 -2;35445 -2;39089 -2;39767 -2;44010 -1;44136 -1;44443 -1;44555 -1;32982 -1;35573 -1;44950 -1;45056 -1;41309 -2;41817 -2;45539 -2;45618 -2;45850 -1;46085 -1;46130 -1;46189 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13328 B15552.0;24379 B15552.1;25573 B15552.2;31700 B15552.72;33065 B15552.4;32806 B15552.5;35445 B15552.6;39089 B15552.7;39767 B15552.8;32806 B15552.9;35445 B15552.10;39089 B15552.11;39767 B15552.12;44010 B15552.13;44136 B15552.14;44443 B15552.15;44555 B15552.16;32982 B15552.17;35573 B15552.18;44950 B15552.73;45056 B15552.20;41309 B15552.21;41817 B15552.22;45539 B15552.23;45618 B15552.24;41309 B15552.25;41817 B15552.26;45539 B15552.27;45618 B15552.67;45850 B15552.29;46085 B15552.30;46130 B15552.31;46189 B15552.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13325 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-828265) 67108864, degreeTerms% "13325 1;13327 -1;26834 -1;28914 -1;31783 -1;33805 -1;32806 -1;35445 -1;39089 -1;39767 -1;38216 -1;38705 -1;39955 -1;40537 -1;44010 -1;44136 -1;44443 -1;44555 -1;39009 -1;41114 -1;45250 -1;45289 -1;41309 -1;41817 -1;45539 -1;45618 -1;45672 -1;45723 -1;45946 -1;46030 -1;45850 -1;46085 -1;46130 -1;46189 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13327 B15552.69;26834 B15552.33;28914 B15552.34;31783 B15552.35;33805 B15552.36;32806 B15552.5;35445 B15552.6;39089 B15552.7;39767 B15552.8;38216 B15552.37;38705 B15552.38;39955 B15552.39;40537 B15552.40;44010 B15552.13;44136 B15552.14;44443 B15552.15;44555 B15552.16;39009 B15552.41;41114 B15552.64;45250 B15552.43;45289 B15552.74;41309 B15552.21;41817 B15552.22;45539 B15552.23;45618 B15552.24;45672 B15552.45;45723 B15552.46;45946 B15552.47;46030 B15552.48;45850 B15552.29;46085 B15552.30;46130 B15552.31;46189 B15552.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-828265) 67108864, degreeTerms% "13325 1;13327 -1;26834 -1;28914 -1;31783 -1;33805 -1;32806 -1;35445 -1;39089 -1;39767 -1;38216 -1;38705 -1;39955 -1;40537 -1;44010 -1;44136 -1;44443 -1;44555 -1;39009 -1;41114 -1;45250 -1;45289 -1;41309 -1;41817 -1;45539 -1;45618 -1;45672 -1;45723 -1;45946 -1;46030 -1;45850 -1;46085 -1;46130 -1;46189 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13325 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-589441) 67108864, degreeTerms% "13325 1;13326 -1;30906 -1;32511 -1;43865 -1;44884 -1;32982 -1;35573 -1;44950 -1;45056 -1;39009 -2;41114 -2;45250 -2;45289 -2;41309 -2;41817 -2;45539 -2;45618 -2;45672 -1;45723 -1;45946 -1;46030 -1;45850 -1;46085 -1;46130 -1;46189 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13326 B15552.0;30906 B15552.57;32511 B15552.58;43865 B15552.59;44884 B15552.63;32982 B15552.17;35573 B15552.18;44950 B15552.73;45056 B15552.20;39009 B15552.41;41114 B15552.64;45250 B15552.43;45289 B15552.74;41309 B15552.21;41817 B15552.22;45539 B15552.23;45618 B15552.24;39009 B15552.53;41114 B15552.65;45250 B15552.55;45289 B15552.56;41309 B15552.25;41817 B15552.26;45539 B15552.27;45618 B15552.67;45672 B15552.45;45723 B15552.46;45946 B15552.47;46030 B15552.48;45850 B15552.29;46085 B15552.30;46130 B15552.31;46189 B15552.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13331 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-505705) 33554432, degreeTerms% "13331 1;13337 -1;22474 -1;23903 -1;25571 -1;33066 -1;28901 -1;33806 -1;35438 -1;39768 -1;28915 -1;33809 -1;35443 -1;39770 -1;38707 -1;40539 -1;44137 -1;44557 -1;32519 -1;44884 -1;35568 -1;45047 -1;41106 -1;45284 -1;41799 -1;45602 -1;41110 -1;45289 -1;41813 -1;45614 -1;45715 -1;46031 -1;46077 -1;46190 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13337 B15552.0;22474 B15552.61;23903 B15552.62;25571 B15552.2;33066 B15552.4;28901 B15552.34;33806 B15552.36;35438 B15552.6;39768 B15552.8;28915 B15552.50;33809 B15552.52;35443 B15552.10;39770 B15552.12;38707 B15552.38;40539 B15552.40;44137 B15552.14;44557 B15552.16;32519 B15552.58;44884 B15552.60;35568 B15552.18;45047 B15552.20;41106 B15552.64;45284 B15552.70;41799 B15552.22;45602 B15552.24;41110 B15552.65;45289 B15552.71;41813 B15552.26;45614 B15552.67;45715 B15552.46;46031 B15552.48;46077 B15552.30;46190 B15552.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13331 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-713457) 67108864, degreeTerms% "13331 1;13336 -1;23295 -1;23903 -1;31703 -1;33066 -1;31788 -1;33806 -1;39090 -1;39768 -1;31791 -1;33809 -1;39092 -1;39770 -1;39960 -1;40539 -1;44445 -1;44557 -1;43888 -1;44884 -1;44934 -1;45047 -1;45229 -1;45284 -1;45518 -1;45602 -1;45248 -1;45289 -1;45534 -1;45614 -1;45947 -1;46031 -1;46131 -1;46190 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13336 B15552.0;23295 B15552.68;23903 B15552.62;31703 B15552.72;33066 B15552.4;31788 B15552.35;33806 B15552.36;39090 B15552.7;39768 B15552.8;31791 B15552.51;33809 B15552.52;39092 B15552.11;39770 B15552.12;39960 B15552.39;40539 B15552.40;44445 B15552.15;44557 B15552.16;43888 B15552.59;44884 B15552.60;44934 B15552.73;45047 B15552.20;45229 B15552.43;45284 B15552.70;45518 B15552.23;45602 B15552.24;45248 B15552.55;45289 B15552.71;45534 B15552.27;45614 B15552.67;45947 B15552.47;46031 B15552.48;46131 B15552.31;46190 B15552.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15584
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15600

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13331 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-201331) 33554432, degreeTerms% "13331 1;13335 -1;24374 -1;25571 -1;31703 -1;33066 -1;32776 -1;35438 -1;39090 -1;39768 -1;32798 -1;35443 -1;39092 -1;39770 -1;44011 -1;44137 -1;44445 -1;44557 -1;32970 -1;35568 -1;44934 -1;45047 -1;41279 -1;41799 -1;45518 -1;45602 -1;41301 -1;41813 -1;45534 -1;45614 -1;45835 -1;46077 -1;46131 -1;46190 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13335 B15552.0;24374 B15552.1;25571 B15552.2;31703 B15552.72;33066 B15552.4;32776 B15552.5;35438 B15552.6;39090 B15552.7;39768 B15552.8;32798 B15552.9;35443 B15552.10;39092 B15552.11;39770 B15552.12;44011 B15552.13;44137 B15552.14;44445 B15552.15;44557 B15552.16;32970 B15552.17;35568 B15552.18;44934 B15552.73;45047 B15552.20;41279 B15552.21;41799 B15552.22;45518 B15552.23;45602 B15552.24;41301 B15552.25;41813 B15552.26;45534 B15552.27;45614 B15552.67;45835 B15552.29;46077 B15552.30;46131 B15552.31;46190 B15552.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13331 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1119067) 67108864, degreeTerms% "13331 1;13334 -1;26791 -1;28901 -1;31788 -1;33806 -1;32776 -1;35438 -1;39090 -1;39768 -1;38218 -1;38707 -1;39960 -1;40539 -1;44011 -1;44137 -1;44445 -1;44557 -1;38975 -1;41106 -1;45229 -1;45284 -1;41279 -1;41799 -1;45518 -1;45602 -1;45664 -1;45715 -1;45947 -1;46031 -1;45835 -1;46077 -1;46131 -1;46190 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13334 B15552.0;26791 B15552.33;28901 B15552.34;31788 B15552.35;33806 B15552.36;32776 B15552.5;35438 B15552.6;39090 B15552.7;39768 B15552.8;38218 B15552.37;38707 B15552.38;39960 B15552.39;40539 B15552.40;44011 B15552.13;44137 B15552.14;44445 B15552.15;44557 B15552.16;38975 B15552.41;41106 B15552.64;45229 B15552.43;45284 B15552.70;41279 B15552.21;41799 B15552.22;45518 B15552.23;45602 B15552.24;45664 B15552.45;45715 B15552.46;45947 B15552.47;46031 B15552.48;45835 B15552.29;46077 B15552.30;46131 B15552.31;46190 B15552.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13331 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-843789) 67108864, degreeTerms% "13331 1;13333 -1;26835 -1;28915 -1;31791 -1;33809 -1;32798 -1;35443 -1;39092 -1;39770 -1;38218 -1;38707 -1;39960 -1;40539 -1;44011 -1;44137 -1;44445 -1;44557 -1;39030 -1;41110 -1;45248 -1;45289 -1;41301 -1;41813 -1;45534 -1;45614 -1;45664 -1;45715 -1;45947 -1;46031 -1;45835 -1;46077 -1;46131 -1;46190 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13333 B15552.0;26835 B15552.49;28915 B15552.50;31791 B15552.51;33809 B15552.52;32798 B15552.9;35443 B15552.10;39092 B15552.11;39770 B15552.12;38218 B15552.37;38707 B15552.38;39960 B15552.39;40539 B15552.40;44011 B15552.13;44137 B15552.14;44445 B15552.15;44557 B15552.16;39030 B15552.53;41110 B15552.65;45248 B15552.55;45289 B15552.71;41301 B15552.25;41813 B15552.26;45534 B15552.27;45614 B15552.67;45664 B15552.45;45715 B15552.46;45947 B15552.47;46031 B15552.48;45835 B15552.29;46077 B15552.30;46131 B15552.31;46190 B15552.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13331 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1023537) 67108864, degreeTerms% "13331 1;13332 -1;30934 -1;32519 -1;43888 -1;44884 -1;32970 -1;35568 -1;44934 -1;45047 -1;38975 -1;41106 -1;45229 -1;45284 -1;41279 -1;41799 -1;45518 -1;45602 -1;39030 -1;41110 -1;45248 -1;45289 -1;41301 -1;41813 -1;45534 -1;45614 -1;45664 -1;45715 -1;45947 -1;46031 -1;45835 -1;46077 -1;46131 -1;46190 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13332 B15552.0;30934 B15552.57;32519 B15552.58;43888 B15552.59;44884 B15552.60;32970 B15552.17;35568 B15552.18;44934 B15552.73;45047 B15552.20;38975 B15552.41;41106 B15552.64;45229 B15552.43;45284 B15552.70;41279 B15552.21;41799 B15552.22;45518 B15552.23;45602 B15552.24;39030 B15552.53;41110 B15552.65;45248 B15552.55;45289 B15552.71;41301 B15552.25;41813 B15552.26;45534 B15552.27;45614 B15552.67;45664 B15552.45;45715 B15552.46;45947 B15552.47;46031 B15552.48;45835 B15552.29;46077 B15552.30;46131 B15552.31;46190 B15552.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13338 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-99171) 8388608, degreeTerms% "13338 1;13343 -1;22475 -1;23904 -1;25574 -1;33068 -1;28906 -2;33807 -2;35444 -2;39772 -2;38706 -1;40538 -1;44138 -1;44559 -1;32522 -1;44890 -1;35575 -1;45054 -1;41112 -2;45291 -2;41815 -2;45616 -2;45724 -1;46032 -1;46086 -1;46191 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13343 B15552.0;22475 B15552.61;23904 B15552.62;25574 B15552.2;33068 B15552.4;28906 B15552.34;33807 B15552.36;35444 B15552.6;39772 B15552.8;28906 B15552.50;33807 B15552.52;35444 B15552.10;39772 B15552.12;38706 B15552.38;40538 B15552.40;44138 B15552.14;44559 B15552.16;32522 B15552.58;44890 B15552.60;35575 B15552.18;45054 B15552.20;41112 B15552.64;45291 B15552.70;41815 B15552.22;45616 B15552.24;41112 B15552.65;45291 B15552.71;41815 B15552.26;45616 B15552.67;45724 B15552.46;46032 B15552.48;46086 B15552.30;46191 B15552.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13338 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-515571) 33554432, degreeTerms% "13338 1;13342 -1;23296 -1;23904 -1;31707 -1;33068 -1;31789 -2;33807 -2;39094 -2;39772 -2;39959 -1;40538 -1;44447 -1;44559 -1;43889 -1;44890 -1;44949 -1;45054 -1;45242 -2;45291 -2;45536 -2;45616 -2;45948 -1;46032 -1;46132 -1;46191 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13342 B15552.0;23296 B15552.68;23904 B15552.62;31707 B15552.72;33068 B15552.4;31789 B15552.35;33807 B15552.36;39094 B15552.7;39772 B15552.8;31789 B15552.51;33807 B15552.52;39094 B15552.11;39772 B15552.12;39959 B15552.39;40538 B15552.40;44447 B15552.15;44559 B15552.16;43889 B15552.59;44890 B15552.60;44949 B15552.73;45054 B15552.20;45242 B15552.43;45291 B15552.70;45536 B15552.23;45616 B15552.24;45242 B15552.55;45291 B15552.71;45536 B15552.27;45616 B15552.67;45948 B15552.47;46032 B15552.48;46132 B15552.31;46191 B15552.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13338 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-188561) 33554432, degreeTerms% "13338 1;13341 -1;24380 -1;25574 -1;31707 -1;33068 -1;32801 -2;35444 -2;39094 -2;39772 -2;44013 -1;44138 -1;44447 -1;44559 -1;32986 -1;35575 -1;44949 -1;45054 -1;41307 -2;41815 -2;45536 -2;45616 -2;45852 -1;46086 -1;46132 -1;46191 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13341 B15552.0;24380 B15552.1;25574 B15552.2;31707 B15552.72;33068 B15552.4;32801 B15552.5;35444 B15552.6;39094 B15552.7;39772 B15552.8;32801 B15552.9;35444 B15552.10;39094 B15552.11;39772 B15552.12;44013 B15552.13;44138 B15552.14;44447 B15552.15;44559 B15552.16;32986 B15552.17;35575 B15552.18;44949 B15552.73;45054 B15552.20;41307 B15552.21;41815 B15552.22;45536 B15552.23;45616 B15552.24;41307 B15552.25;41815 B15552.26;45536 B15552.27;45616 B15552.67;45852 B15552.29;46086 B15552.30;46132 B15552.31;46191 B15552.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13338 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-499329) 67108864, degreeTerms% "13338 1;13340 -1;26800 -1;28906 -1;31789 -1;33807 -1;32801 -1;35444 -1;39094 -1;39772 -1;38217 -1;38706 -1;39959 -1;40538 -1;44013 -1;44138 -1;44447 -1;44559 -1;38985 -1;41112 -1;45242 -1;45291 -1;41307 -1;41815 -1;45536 -1;45616 -1;45674 -1;45724 -1;45948 -1;46032 -1;45852 -1;46086 -1;46132 -1;46191 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13340 B15552.69;26800 B15552.33;28906 B15552.34;31789 B15552.35;33807 B15552.36;32801 B15552.5;35444 B15552.6;39094 B15552.7;39772 B15552.8;38217 B15552.37;38706 B15552.38;39959 B15552.39;40538 B15552.40;44013 B15552.13;44138 B15552.14;44447 B15552.15;44559 B15552.16;38985 B15552.41;41112 B15552.64;45242 B15552.43;45291 B15552.70;41307 B15552.21;41815 B15552.22;45536 B15552.23;45616 B15552.24;45674 B15552.45;45724 B15552.46;45948 B15552.47;46032 B15552.48;45852 B15552.29;46086 B15552.30;46132 B15552.31;46191 B15552.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-499329) 67108864, degreeTerms% "13338 1;13340 -1;26800 -1;28906 -1;31789 -1;33807 -1;32801 -1;35444 -1;39094 -1;39772 -1;38217 -1;38706 -1;39959 -1;40538 -1;44013 -1;44138 -1;44447 -1;44559 -1;38985 -1;41112 -1;45242 -1;45291 -1;41307 -1;41815 -1;45536 -1;45616 -1;45674 -1;45724 -1;45948 -1;46032 -1;45852 -1;46086 -1;46132 -1;46191 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13338 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-538147) 67108864, degreeTerms% "13338 1;13339 -1;30937 -1;32522 -1;43889 -1;44890 -1;32986 -1;35575 -1;44949 -1;45054 -1;38985 -2;41112 -2;45242 -2;45291 -2;41307 -2;41815 -2;45536 -2;45616 -2;45674 -1;45724 -1;45948 -1;46032 -1;45852 -1;46086 -1;46132 -1;46191 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13339 B15552.0;30937 B15552.57;32522 B15552.58;43889 B15552.59;44890 B15552.60;32986 B15552.17;35575 B15552.18;44949 B15552.73;45054 B15552.20;38985 B15552.41;41112 B15552.64;45242 B15552.43;45291 B15552.70;41307 B15552.21;41815 B15552.22;45536 B15552.23;45616 B15552.24;38985 B15552.53;41112 B15552.65;45242 B15552.55;45291 B15552.71;41307 B15552.25;41815 B15552.26;45536 B15552.27;45616 B15552.67;45674 B15552.45;45724 B15552.46;45948 B15552.47;46032 B15552.48;45852 B15552.29;46086 B15552.30;46132 B15552.31;46191 B15552.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13344 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2111085) 67108864, degreeTerms% "13344 1;13349 -1;22476 -1;23905 -1;25583 -1;33074 -1;28916 -2;33816 -2;35454 -2;39780 -2;38709 -1;40541 -1;44139 -1;44560 -1;32508 -1;44883 -1;35576 -1;45063 -1;41119 -2;45292 -2;41832 -2;45623 -2;45725 -1;46033 -1;46087 -1;46192 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13349 B15552.0;22476 B15552.61;23905 B15552.62;25583 B15552.2;33074 B15552.4;28916 B15552.34;33816 B15552.36;35454 B15552.6;39780 B15552.8;28916 B15552.50;33816 B15552.52;35454 B15552.10;39780 B15552.12;38709 B15552.38;40541 B15552.40;44139 B15552.14;44560 B15552.16;32508 B15552.58;44883 B15552.63;35576 B15552.18;45063 B15552.20;41119 B15552.42;45292 B15552.74;41832 B15552.22;45623 B15552.75;41119 B15552.54;45292 B15552.56;41832 B15552.26;45623 B15552.28;45725 B15552.46;46033 B15552.48;46087 B15552.30;46192 B15552.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13344 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1974107) 67108864, degreeTerms% "13344 1;13348 -1;23297 -1;23905 -1;31708 -1;33074 -1;31802 -2;33816 -2;39102 -2;39780 -2;39970 -1;40541 -1;44454 -1;44560 -1;43863 -1;44883 -1;44962 -1;45063 -1;45259 -2;45292 -2;45560 -2;45623 -2;45949 -1;46033 -1;46133 -1;46192 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13348 B15552.0;23297 B15552.68;23905 B15552.62;31708 B15552.72;33074 B15552.4;31802 B15552.35;33816 B15552.36;39102 B15552.7;39780 B15552.8;31802 B15552.51;33816 B15552.52;39102 B15552.11;39780 B15552.12;39970 B15552.39;40541 B15552.40;44454 B15552.15;44560 B15552.16;43863 B15552.59;44883 B15552.63;44962 B15552.73;45063 B15552.20;45259 B15552.43;45292 B15552.74;45560 B15552.23;45623 B15552.75;45259 B15552.55;45292 B15552.56;45560 B15552.27;45623 B15552.28;45949 B15552.47;46033 B15552.48;46133 B15552.31;46192 B15552.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13344 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-936247) 33554432, degreeTerms% "13344 1;13347 -1;24409 -1;25583 -1;31708 -1;33074 -1;32851 -2;35454 -2;39102 -2;39780 -2;44015 -1;44139 -1;44454 -1;44560 -1;33000 -1;35576 -1;44962 -1;45063 -1;41354 -2;41832 -2;45560 -2;45623 -2;45877 -1;46087 -1;46133 -1;46192 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13347 B15552.0;24409 B15552.1;25583 B15552.2;31708 B15552.72;33074 B15552.4;32851 B15552.5;35454 B15552.6;39102 B15552.7;39780 B15552.8;32851 B15552.9;35454 B15552.10;39102 B15552.11;39780 B15552.12;44015 B15552.13;44139 B15552.14;44454 B15552.15;44560 B15552.16;33000 B15552.17;35576 B15552.18;44962 B15552.73;45063 B15552.20;41354 B15552.21;41832 B15552.22;45560 B15552.23;45623 B15552.75;41354 B15552.25;41832 B15552.26;45560 B15552.27;45623 B15552.28;45877 B15552.29;46087 B15552.30;46133 B15552.31;46192 B15552.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13344 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-621723) 33554432, degreeTerms% "13344 1;13346 -1;26836 -1;28916 -1;31802 -1;33816 -1;32851 -1;35454 -1;39102 -1;39780 -1;38220 -1;38709 -1;39970 -1;40541 -1;44015 -1;44139 -1;44454 -1;44560 -1;39004 -1;41119 -1;45259 -1;45292 -1;41354 -1;41832 -1;45560 -1;45623 -1;45679 -1;45725 -1;45949 -1;46033 -1;45877 -1;46087 -1;46133 -1;46192 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13346 B15552.69;26836 B15552.33;28916 B15552.34;31802 B15552.35;33816 B15552.36;32851 B15552.5;35454 B15552.6;39102 B15552.7;39780 B15552.8;38220 B15552.37;38709 B15552.38;39970 B15552.39;40541 B15552.40;44015 B15552.13;44139 B15552.14;44454 B15552.15;44560 B15552.16;39004 B15552.41;41119 B15552.42;45259 B15552.43;45292 B15552.74;41354 B15552.21;41832 B15552.22;45560 B15552.23;45623 B15552.75;45679 B15552.45;45725 B15552.46;45949 B15552.47;46033 B15552.48;45877 B15552.29;46087 B15552.30;46133 B15552.31;46192 B15552.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-621723) 33554432, degreeTerms% "13344 1;13346 -1;26836 -1;28916 -1;31802 -1;33816 -1;32851 -1;35454 -1;39102 -1;39780 -1;38220 -1;38709 -1;39970 -1;40541 -1;44015 -1;44139 -1;44454 -1;44560 -1;39004 -1;41119 -1;45259 -1;45292 -1;41354 -1;41832 -1;45560 -1;45623 -1;45679 -1;45725 -1;45949 -1;46033 -1;45877 -1;46087 -1;46133 -1;46192 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13344 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1182233) 33554432, degreeTerms% "13344 1;13345 -1;30900 -1;32508 -1;43863 -1;44883 -1;33000 -1;35576 -1;44962 -1;45063 -1;39004 -2;41119 -2;45259 -2;45292 -2;41354 -2;41832 -2;45560 -2;45623 -2;45679 -1;45725 -1;45949 -1;46033 -1;45877 -1;46087 -1;46133 -1;46192 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13345 B15552.0;30900 B15552.57;32508 B15552.58;43863 B15552.59;44883 B15552.63;33000 B15552.17;35576 B15552.18;44962 B15552.73;45063 B15552.20;39004 B15552.41;41119 B15552.42;45259 B15552.43;45292 B15552.74;41354 B15552.21;41832 B15552.22;45560 B15552.23;45623 B15552.75;39004 B15552.53;41119 B15552.54;45259 B15552.55;45292 B15552.56;41354 B15552.25;41832 B15552.26;45560 B15552.27;45623 B15552.28;45679 B15552.45;45725 B15552.46;45949 B15552.47;46033 B15552.48;45877 B15552.29;46087 B15552.30;46133 B15552.31;46192 B15552.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15600
end
