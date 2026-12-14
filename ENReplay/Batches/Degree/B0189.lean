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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows12096
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885
public import ENReplay.Keys.P019
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P042
public import ENReplay.Keys.P044
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P057
public import ENReplay.Keys.P061
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887
public import ENReplay.Keys.P041
public import ENReplay.Keys.P045
public import ENReplay.Keys.P050
public import ENReplay.Keys.P065

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows12096

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09981 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (208489) 67108864, degreeTerms% "09981 1;09986 -1;19062 -1;20264 -1;21106 -1;21216 -1;27726 -1;28754 -1;31445 -1;31574 -1;27823 -1;29799 -1;33353 -1;33641 -1;33161 -1;37177 -1;39239 -1;39408 -1;32262 -1;32463 -1;33437 -1;33737 -1;38494 -1;38655 -1;39511 -1;39693 -1;39153 -1;40942 -1;41254 -1;41345 -1;40365 -1;41536 -1;41718 -1;41823 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09986 B12096.0;19062 B12096.1;20264 B12096.2;21106 B12096.3;21216 B12096.4;27726 B12096.5;28754 B12096.6;31445 B12096.7;31574 B12096.8;27823 B12096.9;29799 B12096.10;33353 B12096.11;33641 B12096.12;33161 B12096.13;37177 B12096.14;39239 B12096.15;39408 B12096.16;32262 B12096.17;32463 B12096.18;33437 B12096.19;33737 B12096.20;38494 B12096.21;38655 B12096.22;39511 B12096.23;39693 B12096.24;39153 B12096.25;40942 B12096.26;41254 B12096.27;41345 B12096.28;40365 B12096.29;41536 B12096.30;41718 B12096.31;41823 B12096.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09981 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-729583) 67108864, degreeTerms% "09981 1;09985 -1;19547 -1;20311 -1;21106 -1;21216 -1;28361 -1;28835 -1;31445 -1;31574 -1;32189 -1;32402 -1;33353 -1;33641 -1;38476 -1;38582 -1;39239 -1;39408 -1;29136 -1;29856 -1;33437 -1;33737 -1;37310 -1;37436 -1;39511 -1;39693 -1;40990 -1;41067 -1;41254 -1;41345 -1;41582 -1;41631 -1;41718 -1;41823 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09985 B12096.0;19547 B12096.33;20311 B12096.34;21106 B12096.3;21216 B12096.4;28361 B12096.35;28835 B12096.36;31445 B12096.7;31574 B12096.8;32189 B12096.37;32402 B12096.38;33353 B12096.11;33641 B12096.12;38476 B12096.39;38582 B12096.40;39239 B12096.15;39408 B12096.16;29136 B12096.41;29856 B12096.42;33437 B12096.19;33737 B12096.20;37310 B12096.43;37436 B12096.44;39511 B12096.23;39693 B12096.24;40990 B12096.45;41067 B12096.46;41254 B12096.27;41345 B12096.28;41582 B12096.47;41631 B12096.48;41718 B12096.31;41823 B12096.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09981 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1840403) 67108864, degreeTerms% "09981 1;09984 -1;22235 -1;24971 -1;27726 -1;28754 -1;28361 -1;28835 -1;31445 -1;31574 -1;23697 -1;32719 -1;33161 -1;37177 -1;38476 -1;38582 -1;39239 -1;39408 -1;28664 -1;34994 -1;38494 -1;38655 -1;37310 -1;37436 -1;39511 -1;39693 -1;33529 -1;39290 -1;40365 -1;41536 -1;41582 -1;41631 -1;41718 -1;41823 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09984 B12096.0;22235 B12096.49;24971 B12096.50;27726 B12096.5;28754 B12096.6;28361 B12096.35;28835 B12096.36;31445 B12096.7;31574 B12096.8;23697 B12096.51;32719 B12096.52;33161 B12096.13;37177 B12096.14;38476 B12096.39;38582 B12096.40;39239 B12096.15;39408 B12096.16;28664 B12096.53;34994 B12096.54;38494 B12096.21;38655 B12096.22;37310 B12096.43;37436 B12096.44;39511 B12096.23;39693 B12096.24;33529 B12096.55;39290 B12096.56;40365 B12096.29;41536 B12096.30;41582 B12096.47;41631 B12096.48;41718 B12096.31;41823 B12096.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09981 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (230981) 33554432, degreeTerms% "09981 1;09983 -1;22739 -1;27604 -1;27823 -1;29799 -1;32189 -1;32402 -1;33353 -1;33641 -1;23697 -1;32719 -1;33161 -1;37177 -1;38476 -1;38582 -1;39239 -1;39408 -1;31398 -1;38807 -1;39153 -1;40942 -1;40990 -1;41067 -1;41254 -1;41345 -1;33529 -1;39290 -1;40365 -1;41536 -1;41582 -1;41631 -1;41718 -1;41823 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09983 B12096.0;22739 B12096.57;27604 B12096.58;27823 B12096.9;29799 B12096.10;32189 B12096.37;32402 B12096.38;33353 B12096.11;33641 B12096.12;23697 B12096.51;32719 B12096.52;33161 B12096.13;37177 B12096.14;38476 B12096.39;38582 B12096.40;39239 B12096.15;39408 B12096.16;31398 B12096.59;38807 B12096.60;39153 B12096.25;40942 B12096.26;40990 B12096.45;41067 B12096.46;41254 B12096.27;41345 B12096.28;33529 B12096.55;39290 B12096.56;40365 B12096.29;41536 B12096.30;41582 B12096.47;41631 B12096.48;41718 B12096.31;41823 B12096.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09981 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-938517) 33554432, degreeTerms% "09981 1;09982 -1;26024 -1;27689 -1;32262 -1;32463 -1;29136 -1;29856 -1;33437 -1;33737 -1;28664 -1;34994 -1;38494 -1;38655 -1;37310 -1;37436 -1;39511 -1;39693 -1;31398 -1;38807 -1;39153 -1;40942 -1;40990 -1;41067 -1;41254 -1;41345 -1;33529 -1;39290 -1;40365 -1;41536 -1;41582 -1;41631 -1;41718 -1;41823 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09982 B12096.0;26024 B12096.61;27689 B12096.62;32262 B12096.17;32463 B12096.18;29136 B12096.41;29856 B12096.42;33437 B12096.19;33737 B12096.20;28664 B12096.53;34994 B12096.54;38494 B12096.21;38655 B12096.22;37310 B12096.43;37436 B12096.44;39511 B12096.23;39693 B12096.24;31398 B12096.59;38807 B12096.60;39153 B12096.25;40942 B12096.26;40990 B12096.45;41067 B12096.46;41254 B12096.27;41345 B12096.28;33529 B12096.55;39290 B12096.56;40365 B12096.29;41536 B12096.30;41582 B12096.47;41631 B12096.48;41718 B12096.31;41823 B12096.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09988 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1931251) 67108864, degreeTerms% "09988 1;09994 -1;18334 -1;20265 -1;20312 -1;21218 -1;24974 -1;28756 -1;28836 -1;31576 -1;27605 -1;29801 -1;32403 -1;33642 -1;32728 -1;37179 -1;38583 -1;39409 -1;27679 -1;32461 -1;29855 -1;33735 -1;34996 -1;38656 -1;37438 -1;39694 -1;38815 -1;40943 -1;41068 -1;41346 -1;39299 -1;41537 -1;41632 -1;41824 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09994 B12096.0;18334 B12096.63;20265 B12096.2;20312 B12096.34;21218 B12096.4;24974 B12096.50;28756 B12096.6;28836 B12096.36;31576 B12096.8;27605 B12096.58;29801 B12096.10;32403 B12096.38;33642 B12096.12;32728 B12096.52;37179 B12096.14;38583 B12096.40;39409 B12096.16;27679 B12096.62;32461 B12096.18;29855 B12096.42;33735 B12096.20;34996 B12096.54;38656 B12096.22;37438 B12096.44;39694 B12096.24;38815 B12096.60;40943 B12096.26;41068 B12096.46;41346 B12096.28;39299 B12096.56;41537 B12096.30;41632 B12096.48;41824 B12096.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09988 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-29413) 16777216, degreeTerms% "09988 1;09993 -1;19063 -1;20265 -1;21108 -1;21218 -1;27728 -1;28756 -1;31447 -1;31576 -1;27824 -1;29801 -1;33354 -1;33642 -1;33169 -1;37179 -1;39240 -1;39409 -1;32257 -1;32461 -1;33435 -1;33735 -1;38500 -1;38656 -1;39512 -1;39694 -1;39156 -1;40943 -1;41255 -1;41346 -1;40370 -1;41537 -1;41719 -1;41824 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09993 B12096.0;19063 B12096.1;20265 B12096.2;21108 B12096.3;21218 B12096.4;27728 B12096.5;28756 B12096.6;31447 B12096.7;31576 B12096.8;27824 B12096.9;29801 B12096.10;33354 B12096.11;33642 B12096.12;33169 B12096.13;37179 B12096.14;39240 B12096.15;39409 B12096.16;32257 B12096.17;32461 B12096.18;33435 B12096.19;33735 B12096.20;38500 B12096.21;38656 B12096.22;39512 B12096.23;39694 B12096.24;39156 B12096.25;40943 B12096.26;41255 B12096.27;41346 B12096.28;40370 B12096.29;41537 B12096.30;41719 B12096.31;41824 B12096.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09988 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-4146815) 67108864, degreeTerms% "09988 1;09992 -1;19548 -1;20312 -1;21108 -1;21218 -1;28362 -1;28836 -1;31447 -1;31576 -1;32190 -1;32403 -1;33354 -1;33642 -1;38477 -1;38583 -1;39240 -1;39409 -1;29133 -1;29855 -1;33435 -1;33735 -1;37312 -1;37438 -1;39512 -1;39694 -1;40991 -1;41068 -1;41255 -1;41346 -1;41583 -1;41632 -1;41719 -1;41824 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09992 B12096.0;19548 B12096.33;20312 B12096.34;21108 B12096.3;21218 B12096.4;28362 B12096.35;28836 B12096.36;31447 B12096.7;31576 B12096.8;32190 B12096.37;32403 B12096.38;33354 B12096.11;33642 B12096.12;38477 B12096.39;38583 B12096.40;39240 B12096.15;39409 B12096.16;29133 B12096.41;29855 B12096.42;33435 B12096.19;33735 B12096.20;37312 B12096.43;37438 B12096.44;39512 B12096.23;39694 B12096.24;40991 B12096.64;41068 B12096.46;41255 B12096.27;41346 B12096.28;41583 B12096.47;41632 B12096.48;41719 B12096.31;41824 B12096.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09988 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1186609) 67108864, degreeTerms% "09988 1;09991 -1;22242 -1;24974 -1;27728 -1;28756 -1;28362 -1;28836 -1;31447 -1;31576 -1;23703 -1;32728 -1;33169 -1;37179 -1;38477 -1;38583 -1;39240 -1;39409 -1;28668 -1;34996 -1;38500 -1;38656 -1;37312 -1;37438 -1;39512 -1;39694 -1;33536 -1;39299 -1;40370 -1;41537 -1;41583 -1;41632 -1;41719 -1;41824 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09991 B12096.0;22242 B12096.49;24974 B12096.50;27728 B12096.5;28756 B12096.6;28362 B12096.35;28836 B12096.36;31447 B12096.7;31576 B12096.8;23703 B12096.51;32728 B12096.52;33169 B12096.13;37179 B12096.14;38477 B12096.39;38583 B12096.40;39240 B12096.15;39409 B12096.16;28668 B12096.53;34996 B12096.54;38500 B12096.21;38656 B12096.22;37312 B12096.43;37438 B12096.44;39512 B12096.23;39694 B12096.24;33536 B12096.55;39299 B12096.56;40370 B12096.29;41537 B12096.30;41583 B12096.47;41632 B12096.48;41719 B12096.31;41824 B12096.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09988 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-468395) 16777216, degreeTerms% "09988 1;09990 -1;22743 -1;27605 -1;27824 -1;29801 -1;32190 -1;32403 -1;33354 -1;33642 -1;23703 -1;32728 -1;33169 -1;37179 -1;38477 -1;38583 -1;39240 -1;39409 -1;31400 -1;38815 -1;39156 -1;40943 -1;40991 -1;41068 -1;41255 -1;41346 -1;33536 -1;39299 -1;40370 -1;41537 -1;41583 -1;41632 -1;41719 -1;41824 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09990 B12096.0;22743 B12096.57;27605 B12096.58;27824 B12096.9;29801 B12096.10;32190 B12096.37;32403 B12096.38;33354 B12096.11;33642 B12096.12;23703 B12096.51;32728 B12096.52;33169 B12096.13;37179 B12096.14;38477 B12096.39;38583 B12096.40;39240 B12096.15;39409 B12096.16;31400 B12096.59;38815 B12096.60;39156 B12096.25;40943 B12096.26;40991 B12096.64;41068 B12096.46;41255 B12096.27;41346 B12096.28;33536 B12096.55;39299 B12096.56;40370 B12096.29;41537 B12096.30;41583 B12096.47;41632 B12096.48;41719 B12096.31;41824 B12096.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09988 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-34841) 8388608, degreeTerms% "09988 1;09989 -1;25997 -1;27679 -1;32257 -1;32461 -1;29133 -1;29855 -1;33435 -1;33735 -1;28668 -1;34996 -1;38500 -1;38656 -1;37312 -1;37438 -1;39512 -1;39694 -1;31400 -1;38815 -1;39156 -1;40943 -1;40991 -1;41068 -1;41255 -1;41346 -1;33536 -1;39299 -1;40370 -1;41537 -1;41583 -1;41632 -1;41719 -1;41824 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09989 B12096.0;25997 B12096.61;27679 B12096.62;32257 B12096.17;32461 B12096.18;29133 B12096.41;29855 B12096.42;33435 B12096.19;33735 B12096.20;28668 B12096.53;34996 B12096.54;38500 B12096.21;38656 B12096.22;37312 B12096.43;37438 B12096.44;39512 B12096.23;39694 B12096.24;31400 B12096.59;38815 B12096.60;39156 B12096.25;40943 B12096.26;40991 B12096.64;41068 B12096.46;41255 B12096.27;41346 B12096.28;33536 B12096.55;39299 B12096.56;40370 B12096.29;41537 B12096.30;41583 B12096.47;41632 B12096.48;41719 B12096.31;41824 B12096.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09995 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-570015) 67108864, degreeTerms% "09995 1;10001 -1;18335 -1;20266 -1;20305 -1;21219 -1;24972 -1;28757 -1;28823 -1;31577 -1;27606 -1;29804 -1;32405 -1;33645 -1;32721 -1;37181 -1;38587 -1;39413 -1;27686 -1;32453 -1;29850 -1;33723 -1;34991 -1;38646 -1;37426 -1;39673 -1;38808 -1;40947 -1;41062 -1;41347 -1;39291 -1;41538 -1;41633 -1;41825 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10001 B12096.0;18335 B12096.63;20266 B12096.2;20305 B12096.34;21219 B12096.4;24972 B12096.50;28757 B12096.6;28823 B12096.36;31577 B12096.8;27606 B12096.58;29804 B12096.10;32405 B12096.38;33645 B12096.12;32721 B12096.52;37181 B12096.14;38587 B12096.40;39413 B12096.16;27686 B12096.62;32453 B12096.18;29850 B12096.65;33723 B12096.20;34991 B12096.54;38646 B12096.22;37426 B12096.44;39673 B12096.24;38808 B12096.60;40947 B12096.26;41062 B12096.46;41347 B12096.28;39291 B12096.56;41538 B12096.30;41633 B12096.66;41825 B12096.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09995 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-853825) 33554432, degreeTerms% "09995 1;10000 -1;19068 -1;20266 -1;21112 -1;21219 -1;27731 -1;28757 -1;31448 -1;31577 -1;27831 -1;29804 -1;33359 -1;33645 -1;33164 -1;37181 -1;39244 -1;39413 -1;32248 -1;32453 -1;33423 -1;33723 -1;38497 -1;38646 -1;39491 -1;39673 -1;39155 -1;40947 -1;41256 -1;41347 -1;40367 -1;41538 -1;41720 -1;41825 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10000 B12096.0;19068 B12096.1;20266 B12096.2;21112 B12096.3;21219 B12096.4;27731 B12096.5;28757 B12096.6;31448 B12096.7;31577 B12096.8;27831 B12096.9;29804 B12096.10;33359 B12096.11;33645 B12096.12;33164 B12096.13;37181 B12096.14;39244 B12096.15;39413 B12096.16;32248 B12096.17;32453 B12096.18;33423 B12096.19;33723 B12096.20;38497 B12096.21;38646 B12096.22;39491 B12096.23;39673 B12096.24;39155 B12096.25;40947 B12096.26;41256 B12096.27;41347 B12096.28;40367 B12096.29;41538 B12096.30;41720 B12096.31;41825 B12096.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09995 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1843245) 33554432, degreeTerms% "09995 1;09999 -1;19512 -1;20305 -1;21112 -1;21219 -1;28349 -1;28823 -1;31448 -1;31577 -1;32193 -1;32405 -1;33359 -1;33645 -1;38479 -1;38587 -1;39244 -1;39413 -1;29091 -1;29850 -1;33423 -1;33723 -1;37292 -1;37426 -1;39491 -1;39673 -1;40985 -1;41062 -1;41256 -1;41347 -1;41584 -1;41633 -1;41720 -1;41825 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09999 B12096.0;19512 B12096.33;20305 B12096.34;21112 B12096.3;21219 B12096.4;28349 B12096.35;28823 B12096.36;31448 B12096.7;31577 B12096.8;32193 B12096.37;32405 B12096.38;33359 B12096.11;33645 B12096.12;38479 B12096.39;38587 B12096.40;39244 B12096.15;39413 B12096.16;29091 B12096.41;29850 B12096.65;33423 B12096.19;33723 B12096.20;37292 B12096.43;37426 B12096.44;39491 B12096.23;39673 B12096.24;40985 B12096.64;41062 B12096.46;41256 B12096.27;41347 B12096.28;41584 B12096.67;41633 B12096.66;41720 B12096.31;41825 B12096.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09995 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (12665) 4194304, degreeTerms% "09995 1;09998 -1;22236 -1;24972 -1;27731 -1;28757 -1;28349 -1;28823 -1;31448 -1;31577 -1;23698 -1;32721 -1;33164 -1;37181 -1;38479 -1;38587 -1;39244 -1;39413 -1;28665 -1;34991 -1;38497 -1;38646 -1;37292 -1;37426 -1;39491 -1;39673 -1;33531 -1;39291 -1;40367 -1;41538 -1;41584 -1;41633 -1;41720 -1;41825 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09998 B12096.0;22236 B12096.49;24972 B12096.50;27731 B12096.5;28757 B12096.6;28349 B12096.35;28823 B12096.36;31448 B12096.7;31577 B12096.8;23698 B12096.51;32721 B12096.52;33164 B12096.13;37181 B12096.14;38479 B12096.39;38587 B12096.40;39244 B12096.15;39413 B12096.16;28665 B12096.53;34991 B12096.54;38497 B12096.21;38646 B12096.22;37292 B12096.43;37426 B12096.44;39491 B12096.23;39673 B12096.24;33531 B12096.55;39291 B12096.56;40367 B12096.29;41538 B12096.30;41584 B12096.67;41633 B12096.66;41720 B12096.31;41825 B12096.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09995 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-511229) 16777216, degreeTerms% "09995 1;09997 -1;22740 -1;27606 -1;27831 -1;29804 -1;32193 -1;32405 -1;33359 -1;33645 -1;23698 -1;32721 -1;33164 -1;37181 -1;38479 -1;38587 -1;39244 -1;39413 -1;31399 -1;38808 -1;39155 -1;40947 -1;40985 -1;41062 -1;41256 -1;41347 -1;33531 -1;39291 -1;40367 -1;41538 -1;41584 -1;41633 -1;41720 -1;41825 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09997 B12096.0;22740 B12096.57;27606 B12096.58;27831 B12096.9;29804 B12096.10;32193 B12096.37;32405 B12096.38;33359 B12096.11;33645 B12096.12;23698 B12096.51;32721 B12096.52;33164 B12096.13;37181 B12096.14;38479 B12096.39;38587 B12096.40;39244 B12096.15;39413 B12096.16;31399 B12096.59;38808 B12096.60;39155 B12096.25;40947 B12096.26;40985 B12096.64;41062 B12096.46;41256 B12096.27;41347 B12096.28;33531 B12096.55;39291 B12096.56;40367 B12096.29;41538 B12096.30;41584 B12096.67;41633 B12096.66;41720 B12096.31;41825 B12096.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12096
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12112

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09995 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-234109) 67108864, degreeTerms% "09995 1;09996 -1;26022 -1;27686 -1;32248 -1;32453 -1;29091 -1;29850 -1;33423 -1;33723 -1;28665 -1;34991 -1;38497 -1;38646 -1;37292 -1;37426 -1;39491 -1;39673 -1;31399 -1;38808 -1;39155 -1;40947 -1;40985 -1;41062 -1;41256 -1;41347 -1;33531 -1;39291 -1;40367 -1;41538 -1;41584 -1;41633 -1;41720 -1;41825 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09996 B12096.0;26022 B12096.61;27686 B12096.62;32248 B12096.17;32453 B12096.18;29091 B12096.41;29850 B12096.65;33423 B12096.19;33723 B12096.20;28665 B12096.53;34991 B12096.54;38497 B12096.21;38646 B12096.22;37292 B12096.43;37426 B12096.44;39491 B12096.23;39673 B12096.24;31399 B12096.59;38808 B12096.60;39155 B12096.25;40947 B12096.26;40985 B12096.64;41062 B12096.46;41256 B12096.27;41347 B12096.28;33531 B12096.55;39291 B12096.56;40367 B12096.29;41538 B12096.30;41584 B12096.67;41633 B12096.66;41720 B12096.31;41825 B12096.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10002 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2163735) 67108864, degreeTerms% "10002 1;10008 -1;18336 -1;20267 -1;20309 -1;21221 -1;24975 -1;28758 -1;28832 -1;31579 -1;27597 -1;29802 -1;32404 -1;33644 -1;32724 -1;37183 -1;38588 -1;39414 -1;27688 -1;32457 -1;29853 -1;33728 -1;34998 -1;38650 -1;37431 -1;39679 -1;38810 -1;40946 -1;41065 -1;41348 -1;39294 -1;41539 -1;41634 -1;41826 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10008 B12096.0;18336 B12096.63;20267 B12096.2;20309 B12096.34;21221 B12096.4;24975 B12096.50;28758 B12096.6;28832 B12096.36;31579 B12096.8;27597 B12096.58;29802 B12096.10;32404 B12096.38;33644 B12096.12;32724 B12096.52;37183 B12096.14;38588 B12096.40;39414 B12096.16;27688 B12096.62;32457 B12096.18;29853 B12096.42;33728 B12096.20;34998 B12096.54;38650 B12096.22;37431 B12096.44;39679 B12096.24;38810 B12096.60;40946 B12096.26;41065 B12096.46;41348 B12096.28;39294 B12096.56;41539 B12096.30;41634 B12096.48;41826 B12096.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10002 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3833967) 67108864, degreeTerms% "10002 1;10007 -1;19069 -1;20267 -1;21113 -1;21221 -1;27735 -1;28758 -1;31450 -1;31579 -1;27827 -1;29802 -1;33357 -1;33644 -1;33167 -1;37183 -1;39245 -1;39414 -1;32253 -1;32457 -1;33428 -1;33728 -1;38499 -1;38650 -1;39497 -1;39679 -1;39145 -1;40946 -1;41257 -1;41348 -1;40369 -1;41539 -1;41721 -1;41826 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10007 B12096.0;19069 B12096.1;20267 B12096.2;21113 B12096.3;21221 B12096.4;27735 B12096.5;28758 B12096.6;31450 B12096.7;31579 B12096.8;27827 B12096.9;29802 B12096.10;33357 B12096.11;33644 B12096.12;33167 B12096.13;37183 B12096.14;39245 B12096.15;39414 B12096.16;32253 B12096.17;32457 B12096.18;33428 B12096.19;33728 B12096.20;38499 B12096.21;38650 B12096.22;39497 B12096.23;39679 B12096.24;39145 B12096.25;40946 B12096.26;41257 B12096.27;41348 B12096.28;40369 B12096.29;41539 B12096.30;41721 B12096.31;41826 B12096.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10002 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2259265) 33554432, degreeTerms% "10002 1;10006 -1;19520 -1;20309 -1;21113 -1;21221 -1;28358 -1;28832 -1;31450 -1;31579 -1;32191 -1;32404 -1;33357 -1;33644 -1;38480 -1;38588 -1;39245 -1;39414 -1;29108 -1;29853 -1;33428 -1;33728 -1;37303 -1;37431 -1;39497 -1;39679 -1;40989 -1;41065 -1;41257 -1;41348 -1;41585 -1;41634 -1;41721 -1;41826 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10006 B12096.0;19520 B12096.33;20309 B12096.34;21113 B12096.3;21221 B12096.4;28358 B12096.35;28832 B12096.36;31450 B12096.7;31579 B12096.8;32191 B12096.37;32404 B12096.38;33357 B12096.11;33644 B12096.12;38480 B12096.39;38588 B12096.40;39245 B12096.15;39414 B12096.16;29108 B12096.41;29853 B12096.42;33428 B12096.19;33728 B12096.20;37303 B12096.43;37431 B12096.44;39497 B12096.23;39679 B12096.24;40989 B12096.64;41065 B12096.46;41257 B12096.27;41348 B12096.28;41585 B12096.47;41634 B12096.48;41721 B12096.31;41826 B12096.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10002 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-315293) 33554432, degreeTerms% "10002 1;10005 -1;22239 -1;24975 -1;27735 -1;28758 -1;28358 -1;28832 -1;31450 -1;31579 -1;23700 -1;32724 -1;33167 -1;37183 -1;38480 -1;38588 -1;39245 -1;39414 -1;28671 -1;34998 -1;38499 -1;38650 -1;37303 -1;37431 -1;39497 -1;39679 -1;33534 -1;39294 -1;40369 -1;41539 -1;41585 -1;41634 -1;41721 -1;41826 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10005 B12096.0;22239 B12096.49;24975 B12096.50;27735 B12096.5;28758 B12096.6;28358 B12096.35;28832 B12096.36;31450 B12096.7;31579 B12096.8;23700 B12096.51;32724 B12096.52;33167 B12096.13;37183 B12096.14;38480 B12096.39;38588 B12096.40;39245 B12096.15;39414 B12096.16;28671 B12096.53;34998 B12096.54;38499 B12096.21;38650 B12096.22;37303 B12096.43;37431 B12096.44;39497 B12096.23;39679 B12096.24;33534 B12096.55;39294 B12096.56;40369 B12096.29;41539 B12096.30;41585 B12096.47;41634 B12096.48;41721 B12096.31;41826 B12096.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10002 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-131223) 2097152, degreeTerms% "10002 1;10004 -1;22721 -1;27597 -1;27827 -1;29802 -1;32191 -1;32404 -1;33357 -1;33644 -1;23700 -1;32724 -1;33167 -1;37183 -1;38480 -1;38588 -1;39245 -1;39414 -1;31388 -1;38810 -1;39145 -1;40946 -1;40989 -1;41065 -1;41257 -1;41348 -1;33534 -1;39294 -1;40369 -1;41539 -1;41585 -1;41634 -1;41721 -1;41826 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10004 B12096.0;22721 B12096.57;27597 B12096.58;27827 B12096.9;29802 B12096.10;32191 B12096.37;32404 B12096.38;33357 B12096.11;33644 B12096.12;23700 B12096.51;32724 B12096.52;33167 B12096.13;37183 B12096.14;38480 B12096.39;38588 B12096.40;39245 B12096.15;39414 B12096.16;31388 B12096.68;38810 B12096.60;39145 B12096.25;40946 B12096.26;40989 B12096.64;41065 B12096.46;41257 B12096.27;41348 B12096.28;33534 B12096.55;39294 B12096.56;40369 B12096.29;41539 B12096.30;41585 B12096.47;41634 B12096.48;41721 B12096.31;41826 B12096.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10002 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-6090177) 67108864, degreeTerms% "10002 1;10003 -1;26025 -1;27688 -1;32253 -1;32457 -1;29108 -1;29853 -1;33428 -1;33728 -1;28671 -1;34998 -1;38499 -1;38650 -1;37303 -1;37431 -1;39497 -1;39679 -1;31388 -1;38810 -1;39145 -1;40946 -1;40989 -1;41065 -1;41257 -1;41348 -1;33534 -1;39294 -1;40369 -1;41539 -1;41585 -1;41634 -1;41721 -1;41826 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10003 B12096.0;26025 B12096.61;27688 B12096.62;32253 B12096.17;32457 B12096.18;29108 B12096.41;29853 B12096.42;33428 B12096.19;33728 B12096.20;28671 B12096.53;34998 B12096.54;38499 B12096.21;38650 B12096.22;37303 B12096.43;37431 B12096.44;39497 B12096.23;39679 B12096.24;31388 B12096.68;38810 B12096.60;39145 B12096.25;40946 B12096.26;40989 B12096.64;41065 B12096.46;41257 B12096.27;41348 B12096.28;33534 B12096.55;39294 B12096.56;40369 B12096.29;41539 B12096.30;41585 B12096.47;41634 B12096.48;41721 B12096.31;41826 B12096.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10009 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-473185) 33554432, degreeTerms% "10009 1;10015 -1;18337 -1;20268 -1;20313 -1;21222 -1;24983 -1;28765 -1;28838 -1;31581 -1;27607 -1;29810 -1;32407 -1;33647 -1;32773 -1;37190 -1;38589 -1;39415 -1;27675 -1;32459 -1;29854 -1;33734 -1;34999 -1;38659 -1;37439 -1;39695 -1;38830 -1;40948 -1;41069 -1;41349 -1;39344 -1;41540 -1;41635 -1;41827 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10015 B12096.0;18337 B12096.63;20268 B12096.2;20313 B12096.34;21222 B12096.4;24983 B12096.50;28765 B12096.6;28838 B12096.36;31581 B12096.8;27607 B12096.58;29810 B12096.10;32407 B12096.38;33647 B12096.12;32773 B12096.52;37190 B12096.14;38589 B12096.40;39415 B12096.16;27675 B12096.62;32459 B12096.18;29854 B12096.42;33734 B12096.20;34999 B12096.54;38659 B12096.22;37439 B12096.44;39695 B12096.24;38830 B12096.69;40948 B12096.26;41069 B12096.46;41349 B12096.28;39344 B12096.56;41540 B12096.30;41635 B12096.48;41827 B12096.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10009 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-376533) 33554432, degreeTerms% "10009 1;10014 -1;19070 -1;20268 -1;21122 -1;21222 -1;27736 -1;28765 -1;31458 -1;31581 -1;27832 -1;29810 -1;33361 -1;33647 -1;33221 -1;37190 -1;39246 -1;39415 -1;32255 -1;32459 -1;33434 -1;33734 -1;38528 -1;38659 -1;39513 -1;39695 -1;39174 -1;40948 -1;41258 -1;41349 -1;40402 -1;41540 -1;41722 -1;41827 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10014 B12096.0;19070 B12096.1;20268 B12096.2;21122 B12096.3;21222 B12096.4;27736 B12096.5;28765 B12096.6;31458 B12096.7;31581 B12096.8;27832 B12096.9;29810 B12096.10;33361 B12096.11;33647 B12096.12;33221 B12096.13;37190 B12096.14;39246 B12096.15;39415 B12096.16;32255 B12096.17;32459 B12096.18;33434 B12096.19;33734 B12096.20;38528 B12096.21;38659 B12096.22;39513 B12096.23;39695 B12096.24;39174 B12096.25;40948 B12096.26;41258 B12096.27;41349 B12096.28;40402 B12096.29;41540 B12096.30;41722 B12096.31;41827 B12096.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10009 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-308541) 16777216, degreeTerms% "10009 1;10013 -1;19549 -1;20313 -1;21122 -1;21222 -1;28364 -1;28838 -1;31458 -1;31581 -1;32195 -1;32407 -1;33361 -1;33647 -1;38481 -1;38589 -1;39246 -1;39415 -1;29131 -1;29854 -1;33434 -1;33734 -1;37315 -1;37439 -1;39513 -1;39695 -1;40990 -1;41069 -1;41258 -1;41349 -1;41586 -1;41635 -1;41722 -1;41827 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10013 B12096.0;19549 B12096.33;20313 B12096.34;21122 B12096.3;21222 B12096.4;28364 B12096.35;28838 B12096.36;31458 B12096.7;31581 B12096.8;32195 B12096.37;32407 B12096.38;33361 B12096.11;33647 B12096.12;38481 B12096.39;38589 B12096.40;39246 B12096.15;39415 B12096.16;29131 B12096.41;29854 B12096.42;33434 B12096.19;33734 B12096.20;37315 B12096.43;37439 B12096.44;39513 B12096.23;39695 B12096.24;40990 B12096.64;41069 B12096.46;41258 B12096.27;41349 B12096.28;41586 B12096.47;41635 B12096.48;41722 B12096.31;41827 B12096.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10009 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1294317) 67108864, degreeTerms% "10009 1;10012 -1;22270 -1;24983 -1;27736 -1;28765 -1;28364 -1;28838 -1;31458 -1;31581 -1;23727 -1;32773 -1;33221 -1;37190 -1;38481 -1;38589 -1;39246 -1;39415 -1;28694 -1;34999 -1;38528 -1;38659 -1;37315 -1;37439 -1;39513 -1;39695 -1;33578 -1;39344 -1;40402 -1;41540 -1;41586 -1;41635 -1;41722 -1;41827 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10012 B12096.0;22270 B12096.49;24983 B12096.50;27736 B12096.5;28765 B12096.6;28364 B12096.35;28838 B12096.36;31458 B12096.7;31581 B12096.8;23727 B12096.51;32773 B12096.52;33221 B12096.13;37190 B12096.14;38481 B12096.39;38589 B12096.40;39246 B12096.15;39415 B12096.16;28694 B12096.53;34999 B12096.54;38528 B12096.21;38659 B12096.22;37315 B12096.43;37439 B12096.44;39513 B12096.23;39695 B12096.24;33578 B12096.55;39344 B12096.56;40402 B12096.29;41540 B12096.30;41586 B12096.47;41635 B12096.48;41722 B12096.31;41827 B12096.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10009 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-103187) 8388608, degreeTerms% "10009 1;10011 -1;22753 -1;27607 -1;27832 -1;29810 -1;32195 -1;32407 -1;33361 -1;33647 -1;23727 -1;32773 -1;33221 -1;37190 -1;38481 -1;38589 -1;39246 -1;39415 -1;31398 -1;38830 -1;39174 -1;40948 -1;40990 -1;41069 -1;41258 -1;41349 -1;33578 -1;39344 -1;40402 -1;41540 -1;41586 -1;41635 -1;41722 -1;41827 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10011 B12096.0;22753 B12096.57;27607 B12096.58;27832 B12096.9;29810 B12096.10;32195 B12096.37;32407 B12096.38;33361 B12096.11;33647 B12096.12;23727 B12096.51;32773 B12096.52;33221 B12096.13;37190 B12096.14;38481 B12096.39;38589 B12096.40;39246 B12096.15;39415 B12096.16;31398 B12096.68;38830 B12096.69;39174 B12096.25;40948 B12096.26;40990 B12096.64;41069 B12096.46;41258 B12096.27;41349 B12096.28;33578 B12096.55;39344 B12096.56;40402 B12096.29;41540 B12096.30;41586 B12096.47;41635 B12096.48;41722 B12096.31;41827 B12096.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10009 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-71889) 4194304, degreeTerms% "10009 1;10010 -1;25991 -1;27675 -1;32255 -1;32459 -1;29131 -1;29854 -1;33434 -1;33734 -1;28694 -1;34999 -1;38528 -1;38659 -1;37315 -1;37439 -1;39513 -1;39695 -1;31398 -1;38830 -1;39174 -1;40948 -1;40990 -1;41069 -1;41258 -1;41349 -1;33578 -1;39344 -1;40402 -1;41540 -1;41586 -1;41635 -1;41722 -1;41827 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10010 B12096.0;25991 B12096.61;27675 B12096.62;32255 B12096.17;32459 B12096.18;29131 B12096.41;29854 B12096.42;33434 B12096.19;33734 B12096.20;28694 B12096.53;34999 B12096.54;38528 B12096.21;38659 B12096.22;37315 B12096.43;37439 B12096.44;39513 B12096.23;39695 B12096.24;31398 B12096.68;38830 B12096.69;39174 B12096.25;40948 B12096.26;40990 B12096.64;41069 B12096.46;41258 B12096.27;41349 B12096.28;33578 B12096.55;39344 B12096.56;40402 B12096.29;41540 B12096.30;41586 B12096.47;41635 B12096.48;41722 B12096.31;41827 B12096.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10016 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2261093) 67108864, degreeTerms% "10016 1;10022 -1;18338 -1;20270 -1;20306 -1;21223 -1;24978 -1;28766 -1;28824 -1;31582 -1;27608 -1;29813 -1;32409 -1;33650 -1;32745 -1;37192 -1;38593 -1;39419 -1;27677 -1;32452 -1;29848 -1;33722 -1;34992 -1;38647 -1;37428 -1;39674 -1;38822 -1;40951 -1;41063 -1;41350 -1;39308 -1;41541 -1;41634 -1;41828 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10022 B12096.0;18338 B12096.63;20270 B12096.2;20306 B12096.34;21223 B12096.4;24978 B12096.50;28766 B12096.6;28824 B12096.36;31582 B12096.8;27608 B12096.58;29813 B12096.10;32409 B12096.38;33650 B12096.12;32745 B12096.52;37192 B12096.14;38593 B12096.40;39419 B12096.16;27677 B12096.62;32452 B12096.18;29848 B12096.65;33722 B12096.20;34992 B12096.54;38647 B12096.22;37428 B12096.44;39674 B12096.24;38822 B12096.60;40951 B12096.26;41063 B12096.46;41350 B12096.28;39308 B12096.56;41541 B12096.30;41634 B12096.66;41828 B12096.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10016 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1796497) 67108864, degreeTerms% "10016 1;10021 -1;19075 -1;20270 -1;21124 -1;21223 -1;27739 -1;28766 -1;31459 -1;31582 -1;27839 -1;29813 -1;33365 -1;33650 -1;33196 -1;37192 -1;39250 -1;39419 -1;32246 -1;32452 -1;33422 -1;33722 -1;38522 -1;38647 -1;39492 -1;39674 -1;39169 -1;40951 -1;41259 -1;41350 -1;40387 -1;41541 -1;41723 -1;41828 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10021 B12096.0;19075 B12096.1;20270 B12096.2;21124 B12096.3;21223 B12096.4;27739 B12096.5;28766 B12096.6;31459 B12096.7;31582 B12096.8;27839 B12096.9;29813 B12096.10;33365 B12096.11;33650 B12096.12;33196 B12096.13;37192 B12096.14;39250 B12096.15;39419 B12096.16;32246 B12096.17;32452 B12096.18;33422 B12096.19;33722 B12096.20;38522 B12096.21;38647 B12096.22;39492 B12096.23;39674 B12096.24;39169 B12096.25;40951 B12096.26;41259 B12096.27;41350 B12096.28;40387 B12096.29;41541 B12096.30;41723 B12096.31;41828 B12096.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10016 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-769293) 16777216, degreeTerms% "10016 1;10020 -1;19513 -1;20306 -1;21124 -1;21223 -1;28350 -1;28824 -1;31459 -1;31582 -1;32198 -1;32409 -1;33365 -1;33650 -1;38483 -1;38593 -1;39250 -1;39419 -1;29089 -1;29848 -1;33422 -1;33722 -1;37294 -1;37428 -1;39492 -1;39674 -1;40984 -1;41063 -1;41259 -1;41350 -1;41585 -1;41634 -1;41723 -1;41828 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10020 B12096.0;19513 B12096.33;20306 B12096.34;21124 B12096.3;21223 B12096.4;28350 B12096.35;28824 B12096.36;31459 B12096.7;31582 B12096.8;32198 B12096.37;32409 B12096.38;33365 B12096.11;33650 B12096.12;38483 B12096.39;38593 B12096.40;39250 B12096.15;39419 B12096.16;29089 B12096.41;29848 B12096.65;33422 B12096.19;33722 B12096.20;37294 B12096.43;37428 B12096.44;39492 B12096.23;39674 B12096.24;40984 B12096.64;41063 B12096.46;41259 B12096.27;41350 B12096.28;41585 B12096.67;41634 B12096.66;41723 B12096.31;41828 B12096.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12112
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12128

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10016 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1813947) 67108864, degreeTerms% "10016 1;10019 -1;22249 -1;24978 -1;27739 -1;28766 -1;28350 -1;28824 -1;31459 -1;31582 -1;23711 -1;32745 -1;33196 -1;37192 -1;38483 -1;38593 -1;39250 -1;39419 -1;28676 -1;34992 -1;38522 -1;38647 -1;37294 -1;37428 -1;39492 -1;39674 -1;33553 -1;39308 -1;40387 -1;41541 -1;41585 -1;41634 -1;41723 -1;41828 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10019 B12096.0;22249 B12096.49;24978 B12096.50;27739 B12096.5;28766 B12096.6;28350 B12096.35;28824 B12096.36;31459 B12096.7;31582 B12096.8;23711 B12096.51;32745 B12096.52;33196 B12096.13;37192 B12096.14;38483 B12096.39;38593 B12096.40;39250 B12096.15;39419 B12096.16;28676 B12096.53;34992 B12096.54;38522 B12096.21;38647 B12096.22;37294 B12096.43;37428 B12096.44;39492 B12096.23;39674 B12096.24;33553 B12096.55;39308 B12096.56;40387 B12096.29;41541 B12096.30;41585 B12096.67;41634 B12096.66;41723 B12096.31;41828 B12096.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10016 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-828441) 33554432, degreeTerms% "10016 1;10018 -1;22747 -1;27608 -1;27839 -1;29813 -1;32198 -1;32409 -1;33365 -1;33650 -1;23711 -1;32745 -1;33196 -1;37192 -1;38483 -1;38593 -1;39250 -1;39419 -1;31401 -1;38822 -1;39169 -1;40951 -1;40984 -1;41063 -1;41259 -1;41350 -1;33553 -1;39308 -1;40387 -1;41541 -1;41585 -1;41634 -1;41723 -1;41828 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10018 B12096.0;22747 B12096.57;27608 B12096.58;27839 B12096.9;29813 B12096.10;32198 B12096.37;32409 B12096.38;33365 B12096.11;33650 B12096.12;23711 B12096.51;32745 B12096.52;33196 B12096.13;37192 B12096.14;38483 B12096.39;38593 B12096.40;39250 B12096.15;39419 B12096.16;31401 B12096.68;38822 B12096.60;39169 B12096.25;40951 B12096.26;40984 B12096.64;41063 B12096.46;41259 B12096.27;41350 B12096.28;33553 B12096.55;39308 B12096.56;40387 B12096.29;41541 B12096.30;41585 B12096.67;41634 B12096.66;41723 B12096.31;41828 B12096.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10016 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-170895) 33554432, degreeTerms% "10016 1;10017 -1;25996 -1;27677 -1;32246 -1;32452 -1;29089 -1;29848 -1;33422 -1;33722 -1;28676 -1;34992 -1;38522 -1;38647 -1;37294 -1;37428 -1;39492 -1;39674 -1;31401 -1;38822 -1;39169 -1;40951 -1;40984 -1;41063 -1;41259 -1;41350 -1;33553 -1;39308 -1;40387 -1;41541 -1;41585 -1;41634 -1;41723 -1;41828 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10017 B12096.0;25996 B12096.61;27677 B12096.62;32246 B12096.17;32452 B12096.18;29089 B12096.41;29848 B12096.65;33422 B12096.19;33722 B12096.20;28676 B12096.53;34992 B12096.54;38522 B12096.21;38647 B12096.22;37294 B12096.43;37428 B12096.44;39492 B12096.23;39674 B12096.24;31401 B12096.68;38822 B12096.60;39169 B12096.25;40951 B12096.26;40984 B12096.64;41063 B12096.46;41259 B12096.27;41350 B12096.28;33553 B12096.55;39308 B12096.56;40387 B12096.29;41541 B12096.30;41585 B12096.67;41634 B12096.66;41723 B12096.31;41828 B12096.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10023 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3660949) 33554432, degreeTerms% "10023 1;10029 -1;18339 -1;20271 -1;20310 -1;21224 -1;24984 -1;28767 -1;28833 -1;31583 -1;27598 -1;29811 -1;32408 -1;33649 -1;32763 -1;37194 -1;38594 -1;39420 -1;27678 -1;32456 -1;29852 -1;33727 -1;35001 -1;38651 -1;37432 -1;39680 -1;38821 -1;40950 -1;41066 -1;41351 -1;39329 -1;41542 -1;41636 -1;41829 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10029 B12096.0;18339 B12096.63;20271 B12096.2;20310 B12096.34;21224 B12096.4;24984 B12096.50;28767 B12096.6;28833 B12096.36;31583 B12096.8;27598 B12096.58;29811 B12096.10;32408 B12096.38;33649 B12096.12;32763 B12096.52;37194 B12096.14;38594 B12096.40;39420 B12096.16;27678 B12096.62;32456 B12096.18;29852 B12096.42;33727 B12096.20;35001 B12096.54;38651 B12096.22;37432 B12096.44;39680 B12096.24;38821 B12096.69;40950 B12096.26;41066 B12096.46;41351 B12096.28;39329 B12096.56;41542 B12096.30;41636 B12096.66;41829 B12096.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10023 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2091021) 33554432, degreeTerms% "10023 1;10028 -1;19076 -1;20271 -1;21125 -1;21224 -1;27743 -1;28767 -1;31461 -1;31583 -1;27835 -1;29811 -1;33363 -1;33649 -1;33214 -1;37194 -1;39251 -1;39420 -1;32251 -1;32456 -1;33427 -1;33727 -1;38526 -1;38651 -1;39498 -1;39680 -1;39148 -1;40950 -1;41260 -1;41351 -1;40399 -1;41542 -1;41724 -1;41829 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10028 B12096.0;19076 B12096.1;20271 B12096.2;21125 B12096.3;21224 B12096.4;27743 B12096.5;28767 B12096.6;31461 B12096.7;31583 B12096.8;27835 B12096.9;29811 B12096.10;33363 B12096.11;33649 B12096.12;33214 B12096.13;37194 B12096.14;39251 B12096.15;39420 B12096.16;32251 B12096.17;32456 B12096.18;33427 B12096.19;33727 B12096.20;38526 B12096.21;38651 B12096.22;39498 B12096.23;39680 B12096.24;39148 B12096.25;40950 B12096.26;41260 B12096.27;41351 B12096.28;40399 B12096.29;41542 B12096.30;41724 B12096.31;41829 B12096.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10023 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3961649) 67108864, degreeTerms% "10023 1;10027 -1;19521 -1;20310 -1;21125 -1;21224 -1;28359 -1;28833 -1;31461 -1;31583 -1;32196 -1;32408 -1;33363 -1;33649 -1;38484 -1;38594 -1;39251 -1;39420 -1;29106 -1;29852 -1;33427 -1;33727 -1;37305 -1;37432 -1;39498 -1;39680 -1;40988 -1;41066 -1;41260 -1;41351 -1;41587 -1;41636 -1;41724 -1;41829 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10027 B12096.0;19521 B12096.33;20310 B12096.34;21125 B12096.3;21224 B12096.4;28359 B12096.35;28833 B12096.36;31461 B12096.7;31583 B12096.8;32196 B12096.37;32408 B12096.38;33363 B12096.11;33649 B12096.12;38484 B12096.39;38594 B12096.40;39251 B12096.15;39420 B12096.16;29106 B12096.41;29852 B12096.42;33427 B12096.19;33727 B12096.20;37305 B12096.43;37432 B12096.44;39498 B12096.23;39680 B12096.24;40988 B12096.64;41066 B12096.46;41260 B12096.27;41351 B12096.28;41587 B12096.67;41636 B12096.66;41724 B12096.31;41829 B12096.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10023 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3808453) 67108864, degreeTerms% "10023 1;10026 -1;22264 -1;24984 -1;27743 -1;28767 -1;28359 -1;28833 -1;31461 -1;31583 -1;23721 -1;32763 -1;33214 -1;37194 -1;38484 -1;38594 -1;39251 -1;39420 -1;28697 -1;35001 -1;38526 -1;38651 -1;37305 -1;37432 -1;39498 -1;39680 -1;33571 -1;39329 -1;40399 -1;41542 -1;41587 -1;41636 -1;41724 -1;41829 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10026 B12096.0;22264 B12096.49;24984 B12096.50;27743 B12096.5;28767 B12096.6;28359 B12096.35;28833 B12096.36;31461 B12096.7;31583 B12096.8;23721 B12096.51;32763 B12096.52;33214 B12096.13;37194 B12096.14;38484 B12096.39;38594 B12096.40;39251 B12096.15;39420 B12096.16;28697 B12096.53;35001 B12096.54;38526 B12096.21;38651 B12096.22;37305 B12096.43;37432 B12096.44;39498 B12096.23;39680 B12096.24;33571 B12096.55;39329 B12096.56;40399 B12096.29;41542 B12096.30;41587 B12096.67;41636 B12096.66;41724 B12096.31;41829 B12096.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10023 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3547873) 67108864, degreeTerms% "10023 1;10025 -1;22725 -1;27598 -1;27835 -1;29811 -1;32196 -1;32408 -1;33363 -1;33649 -1;23721 -1;32763 -1;33214 -1;37194 -1;38484 -1;38594 -1;39251 -1;39420 -1;31385 -1;38821 -1;39148 -1;40950 -1;40988 -1;41066 -1;41260 -1;41351 -1;33571 -1;39329 -1;40399 -1;41542 -1;41587 -1;41636 -1;41724 -1;41829 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10025 B12096.0;22725 B12096.57;27598 B12096.58;27835 B12096.9;29811 B12096.10;32196 B12096.37;32408 B12096.38;33363 B12096.11;33649 B12096.12;23721 B12096.51;32763 B12096.52;33214 B12096.13;37194 B12096.14;38484 B12096.39;38594 B12096.40;39251 B12096.15;39420 B12096.16;31385 B12096.68;38821 B12096.69;39148 B12096.25;40950 B12096.26;40988 B12096.64;41066 B12096.46;41260 B12096.27;41351 B12096.28;33571 B12096.55;39329 B12096.56;40399 B12096.29;41542 B12096.30;41587 B12096.67;41636 B12096.66;41724 B12096.31;41829 B12096.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10023 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3186659) 67108864, degreeTerms% "10023 1;10024 -1;25998 -1;27678 -1;32251 -1;32456 -1;29106 -1;29852 -1;33427 -1;33727 -1;28697 -1;35001 -1;38526 -1;38651 -1;37305 -1;37432 -1;39498 -1;39680 -1;31385 -1;38821 -1;39148 -1;40950 -1;40988 -1;41066 -1;41260 -1;41351 -1;33571 -1;39329 -1;40399 -1;41542 -1;41587 -1;41636 -1;41724 -1;41829 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10024 B12096.0;25998 B12096.61;27678 B12096.62;32251 B12096.17;32456 B12096.18;29106 B12096.41;29852 B12096.42;33427 B12096.19;33727 B12096.20;28697 B12096.53;35001 B12096.54;38526 B12096.21;38651 B12096.22;37305 B12096.43;37432 B12096.44;39498 B12096.23;39680 B12096.24;31385 B12096.68;38821 B12096.69;39148 B12096.25;40950 B12096.26;40988 B12096.64;41066 B12096.46;41260 B12096.27;41351 B12096.28;33571 B12096.55;39329 B12096.56;40399 B12096.29;41542 B12096.30;41587 B12096.67;41636 B12096.66;41724 B12096.31;41829 B12096.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10030 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1398271) 67108864, degreeTerms% "10030 1;10036 -1;18340 -1;20272 -1;20303 -1;21225 -1;24976 -1;28769 -1;28820 -1;31585 -1;27609 -1;29819 -1;32415 -1;33659 -1;32738 -1;37199 -1;38607 -1;39433 -1;27684 -1;32450 -1;29845 -1;33719 -1;34990 -1;38643 -1;37422 -1;39668 -1;38816 -1;40952 -1;41060 -1;41352 -1;39300 -1;41543 -1;41631 -1;41830 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10036 B12096.0;18340 B12096.63;20272 B12096.2;20303 B12096.34;21225 B12096.4;24976 B12096.50;28769 B12096.6;28820 B12096.36;31585 B12096.8;27609 B12096.58;29819 B12096.10;32415 B12096.38;33659 B12096.12;32738 B12096.52;37199 B12096.14;38607 B12096.40;39433 B12096.16;27684 B12096.62;32450 B12096.18;29845 B12096.65;33719 B12096.20;34990 B12096.54;38643 B12096.22;37422 B12096.44;39668 B12096.24;38816 B12096.60;40952 B12096.70;41060 B12096.46;41352 B12096.28;39300 B12096.56;41543 B12096.30;41631 B12096.66;41830 B12096.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10030 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3896857) 67108864, degreeTerms% "10030 1;10035 -1;19095 -1;20272 -1;21127 -1;21225 -1;27748 -1;28769 -1;31463 -1;31585 -1;27867 -1;29819 -1;33371 -1;33659 -1;33191 -1;37199 -1;39264 -1;39433 -1;32244 -1;32450 -1;33419 -1;33719 -1;38519 -1;38643 -1;39486 -1;39668 -1;39168 -1;40952 -1;41261 -1;41352 -1;40384 -1;41543 -1;41725 -1;41830 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10035 B12096.0;19095 B12096.1;20272 B12096.2;21127 B12096.71;21225 B12096.4;27748 B12096.5;28769 B12096.6;31463 B12096.7;31585 B12096.8;27867 B12096.9;29819 B12096.10;33371 B12096.72;33659 B12096.12;33191 B12096.13;37199 B12096.14;39264 B12096.15;39433 B12096.16;32244 B12096.17;32450 B12096.18;33419 B12096.19;33719 B12096.20;38519 B12096.21;38643 B12096.22;39486 B12096.23;39668 B12096.24;39168 B12096.25;40952 B12096.70;41261 B12096.27;41352 B12096.28;40384 B12096.29;41543 B12096.30;41725 B12096.31;41830 B12096.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10030 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-475615) 16777216, degreeTerms% "10030 1;10034 -1;19505 -1;20303 -1;21127 -1;21225 -1;28346 -1;28820 -1;31463 -1;31585 -1;32207 -1;32415 -1;33371 -1;33659 -1;38488 -1;38607 -1;39264 -1;39433 -1;29082 -1;29845 -1;33419 -1;33719 -1;37288 -1;37422 -1;39486 -1;39668 -1;40980 -1;41060 -1;41261 -1;41352 -1;41582 -1;41631 -1;41725 -1;41830 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10034 B12096.0;19505 B12096.33;20303 B12096.34;21127 B12096.71;21225 B12096.4;28346 B12096.35;28820 B12096.36;31463 B12096.7;31585 B12096.8;32207 B12096.37;32415 B12096.38;33371 B12096.72;33659 B12096.12;38488 B12096.39;38607 B12096.40;39264 B12096.15;39433 B12096.16;29082 B12096.41;29845 B12096.65;33419 B12096.19;33719 B12096.20;37288 B12096.43;37422 B12096.44;39486 B12096.23;39668 B12096.24;40980 B12096.64;41060 B12096.46;41261 B12096.27;41352 B12096.28;41582 B12096.67;41631 B12096.66;41725 B12096.31;41830 B12096.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10030 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-239009) 33554432, degreeTerms% "10030 1;10033 -1;22243 -1;24976 -1;27748 -1;28769 -1;28346 -1;28820 -1;31463 -1;31585 -1;23704 -1;32738 -1;33191 -1;37199 -1;38488 -1;38607 -1;39264 -1;39433 -1;28673 -1;34990 -1;38519 -1;38643 -1;37288 -1;37422 -1;39486 -1;39668 -1;33548 -1;39300 -1;40384 -1;41543 -1;41582 -1;41631 -1;41725 -1;41830 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10033 B12096.0;22243 B12096.49;24976 B12096.50;27748 B12096.5;28769 B12096.6;28346 B12096.35;28820 B12096.36;31463 B12096.7;31585 B12096.8;23704 B12096.51;32738 B12096.52;33191 B12096.13;37199 B12096.14;38488 B12096.39;38607 B12096.40;39264 B12096.15;39433 B12096.16;28673 B12096.53;34990 B12096.54;38519 B12096.21;38643 B12096.22;37288 B12096.43;37422 B12096.44;39486 B12096.23;39668 B12096.24;33548 B12096.55;39300 B12096.56;40384 B12096.29;41543 B12096.30;41582 B12096.67;41631 B12096.66;41725 B12096.31;41830 B12096.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10030 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3916319) 67108864, degreeTerms% "10030 1;10032 -1;22744 -1;27609 -1;27867 -1;29819 -1;32207 -1;32415 -1;33371 -1;33659 -1;23704 -1;32738 -1;33191 -1;37199 -1;38488 -1;38607 -1;39264 -1;39433 -1;31403 -1;38816 -1;39168 -1;40952 -1;40980 -1;41060 -1;41261 -1;41352 -1;33548 -1;39300 -1;40384 -1;41543 -1;41582 -1;41631 -1;41725 -1;41830 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10032 B12096.0;22744 B12096.57;27609 B12096.58;27867 B12096.9;29819 B12096.10;32207 B12096.37;32415 B12096.38;33371 B12096.72;33659 B12096.12;23704 B12096.51;32738 B12096.52;33191 B12096.13;37199 B12096.14;38488 B12096.39;38607 B12096.40;39264 B12096.15;39433 B12096.16;31403 B12096.59;38816 B12096.60;39168 B12096.25;40952 B12096.70;40980 B12096.64;41060 B12096.46;41261 B12096.27;41352 B12096.28;33548 B12096.55;39300 B12096.56;40384 B12096.29;41543 B12096.30;41582 B12096.67;41631 B12096.66;41725 B12096.31;41830 B12096.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10030 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3188355) 67108864, degreeTerms% "10030 1;10031 -1;26021 -1;27684 -1;32244 -1;32450 -1;29082 -1;29845 -1;33419 -1;33719 -1;28673 -1;34990 -1;38519 -1;38643 -1;37288 -1;37422 -1;39486 -1;39668 -1;31403 -1;38816 -1;39168 -1;40952 -1;40980 -1;41060 -1;41261 -1;41352 -1;33548 -1;39300 -1;40384 -1;41543 -1;41582 -1;41631 -1;41725 -1;41830 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10031 B12096.0;26021 B12096.61;27684 B12096.62;32244 B12096.17;32450 B12096.18;29082 B12096.41;29845 B12096.65;33419 B12096.19;33719 B12096.20;28673 B12096.53;34990 B12096.54;38519 B12096.21;38643 B12096.22;37288 B12096.43;37422 B12096.44;39486 B12096.23;39668 B12096.24;31403 B12096.59;38816 B12096.60;39168 B12096.25;40952 B12096.70;40980 B12096.64;41060 B12096.46;41261 B12096.27;41352 B12096.28;33548 B12096.55;39300 B12096.56;40384 B12096.29;41543 B12096.30;41582 B12096.67;41631 B12096.66;41725 B12096.31;41830 B12096.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10037 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-4790741) 67108864, degreeTerms% "10037 1;10043 -1;18341 -1;20273 -1;20304 -1;21227 -1;24979 -1;28770 -1;28822 -1;31587 -1;27599 -1;29816 -1;32413 -1;33657 -1;32741 -1;37201 -1;38608 -1;39434 -1;27685 -1;32451 -1;29847 -1;33720 -1;34993 -1;38644 -1;37424 -1;39669 -1;38817 -1;40953 -1;41061 -1;41353 -1;39303 -1;41544 -1;41632 -1;41831 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10043 B12096.0;18341 B12096.63;20273 B12096.2;20304 B12096.34;21227 B12096.4;24979 B12096.50;28770 B12096.6;28822 B12096.36;31587 B12096.8;27599 B12096.58;29816 B12096.10;32413 B12096.38;33657 B12096.12;32741 B12096.52;37201 B12096.14;38608 B12096.40;39434 B12096.16;27685 B12096.62;32451 B12096.18;29847 B12096.65;33720 B12096.20;34993 B12096.54;38644 B12096.22;37424 B12096.44;39669 B12096.24;38817 B12096.60;40953 B12096.26;41061 B12096.46;41353 B12096.28;39303 B12096.56;41544 B12096.30;41632 B12096.66;41831 B12096.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12128
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12144

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10037 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3508773) 67108864, degreeTerms% "10037 1;10042 -1;19096 -1;20273 -1;21128 -1;21227 -1;27752 -1;28770 -1;31465 -1;31587 -1;27857 -1;29816 -1;33369 -1;33657 -1;33194 -1;37201 -1;39265 -1;39434 -1;32245 -1;32451 -1;33420 -1;33720 -1;38521 -1;38644 -1;39487 -1;39669 -1;39147 -1;40953 -1;41262 -1;41353 -1;40386 -1;41544 -1;41726 -1;41831 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10042 B12096.0;19096 B12096.1;20273 B12096.2;21128 B12096.3;21227 B12096.4;27752 B12096.5;28770 B12096.6;31465 B12096.7;31587 B12096.8;27857 B12096.9;29816 B12096.10;33369 B12096.11;33657 B12096.12;33194 B12096.13;37201 B12096.14;39265 B12096.15;39434 B12096.16;32245 B12096.17;32451 B12096.18;33420 B12096.19;33720 B12096.20;38521 B12096.21;38644 B12096.22;39487 B12096.23;39669 B12096.24;39147 B12096.25;40953 B12096.26;41262 B12096.27;41353 B12096.28;40386 B12096.29;41544 B12096.30;41726 B12096.31;41831 B12096.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10037 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2620899) 67108864, degreeTerms% "10037 1;10041 -1;19506 -1;20304 -1;21128 -1;21227 -1;28348 -1;28822 -1;31465 -1;31587 -1;32202 -1;32413 -1;33369 -1;33657 -1;38489 -1;38608 -1;39265 -1;39434 -1;29084 -1;29847 -1;33420 -1;33720 -1;37290 -1;37424 -1;39487 -1;39669 -1;40981 -1;41061 -1;41262 -1;41353 -1;41583 -1;41632 -1;41726 -1;41831 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10041 B12096.0;19506 B12096.33;20304 B12096.34;21128 B12096.3;21227 B12096.4;28348 B12096.35;28822 B12096.36;31465 B12096.7;31587 B12096.8;32202 B12096.37;32413 B12096.38;33369 B12096.11;33657 B12096.12;38489 B12096.39;38608 B12096.40;39265 B12096.15;39434 B12096.16;29084 B12096.41;29847 B12096.65;33420 B12096.19;33720 B12096.20;37290 B12096.43;37424 B12096.44;39487 B12096.23;39669 B12096.24;40981 B12096.64;41061 B12096.46;41262 B12096.27;41353 B12096.28;41583 B12096.67;41632 B12096.66;41726 B12096.31;41831 B12096.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10037 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-898161) 33554432, degreeTerms% "10037 1;10040 -1;22246 -1;24979 -1;27752 -1;28770 -1;28348 -1;28822 -1;31465 -1;31587 -1;23707 -1;32741 -1;33194 -1;37201 -1;38489 -1;38608 -1;39265 -1;39434 -1;28679 -1;34993 -1;38521 -1;38644 -1;37290 -1;37424 -1;39487 -1;39669 -1;33551 -1;39303 -1;40386 -1;41544 -1;41583 -1;41632 -1;41726 -1;41831 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10040 B12096.0;22246 B12096.49;24979 B12096.50;27752 B12096.5;28770 B12096.6;28348 B12096.35;28822 B12096.36;31465 B12096.7;31587 B12096.8;23707 B12096.51;32741 B12096.52;33194 B12096.13;37201 B12096.14;38489 B12096.39;38608 B12096.40;39265 B12096.15;39434 B12096.16;28679 B12096.53;34993 B12096.54;38521 B12096.21;38644 B12096.22;37290 B12096.43;37424 B12096.44;39487 B12096.23;39669 B12096.24;33551 B12096.55;39303 B12096.56;40386 B12096.29;41544 B12096.30;41583 B12096.67;41632 B12096.66;41726 B12096.31;41831 B12096.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10037 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-225671) 4194304, degreeTerms% "10037 1;10039 -1;22722 -1;27599 -1;27857 -1;29816 -1;32202 -1;32413 -1;33369 -1;33657 -1;23707 -1;32741 -1;33194 -1;37201 -1;38489 -1;38608 -1;39265 -1;39434 -1;31389 -1;38817 -1;39147 -1;40953 -1;40981 -1;41061 -1;41262 -1;41353 -1;33551 -1;39303 -1;40386 -1;41544 -1;41583 -1;41632 -1;41726 -1;41831 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10039 B12096.0;22722 B12096.57;27599 B12096.58;27857 B12096.9;29816 B12096.10;32202 B12096.37;32413 B12096.38;33369 B12096.11;33657 B12096.12;23707 B12096.51;32741 B12096.52;33194 B12096.13;37201 B12096.14;38489 B12096.39;38608 B12096.40;39265 B12096.15;39434 B12096.16;31389 B12096.68;38817 B12096.60;39147 B12096.25;40953 B12096.26;40981 B12096.64;41061 B12096.46;41262 B12096.27;41353 B12096.28;33551 B12096.55;39303 B12096.56;40386 B12096.29;41544 B12096.30;41583 B12096.67;41632 B12096.66;41726 B12096.31;41831 B12096.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10037 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-672963) 33554432, degreeTerms% "10037 1;10038 -1;26023 -1;27685 -1;32245 -1;32451 -1;29084 -1;29847 -1;33420 -1;33720 -1;28679 -1;34993 -1;38521 -1;38644 -1;37290 -1;37424 -1;39487 -1;39669 -1;31389 -1;38817 -1;39147 -1;40953 -1;40981 -1;41061 -1;41262 -1;41353 -1;33551 -1;39303 -1;40386 -1;41544 -1;41583 -1;41632 -1;41726 -1;41831 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10038 B12096.0;26023 B12096.61;27685 B12096.62;32245 B12096.17;32451 B12096.18;29084 B12096.41;29847 B12096.65;33420 B12096.19;33720 B12096.20;28679 B12096.53;34993 B12096.54;38521 B12096.21;38644 B12096.22;37290 B12096.43;37424 B12096.44;39487 B12096.23;39669 B12096.24;31389 B12096.68;38817 B12096.60;39147 B12096.25;40953 B12096.26;40981 B12096.64;41061 B12096.46;41262 B12096.27;41353 B12096.28;33551 B12096.55;39303 B12096.56;40386 B12096.29;41544 B12096.30;41583 B12096.67;41632 B12096.66;41726 B12096.31;41831 B12096.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10044 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1376111) 67108864, degreeTerms% "10044 1;10050 -1;18342 -1;20274 -1;20307 -1;21228 -1;24985 -1;28772 -1;28831 -1;31589 -1;27595 -1;29814 -1;32411 -1;33656 -1;32759 -1;37204 -1;38609 -1;39435 -1;27687 -1;32455 -1;29851 -1;33725 -1;35002 -1;38648 -1;37429 -1;39675 -1;38816 -1;40952 -1;41064 -1;41354 -1;39324 -1;41545 -1;41635 -1;41832 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10050 B12096.0;18342 B12096.63;20274 B12096.2;20307 B12096.34;21228 B12096.4;24985 B12096.50;28772 B12096.6;28831 B12096.36;31589 B12096.8;27595 B12096.58;29814 B12096.10;32411 B12096.38;33656 B12096.12;32759 B12096.52;37204 B12096.14;38609 B12096.40;39435 B12096.16;27687 B12096.62;32455 B12096.18;29851 B12096.42;33725 B12096.20;35002 B12096.54;38648 B12096.22;37429 B12096.44;39675 B12096.24;38816 B12096.69;40952 B12096.26;41064 B12096.46;41354 B12096.28;39324 B12096.56;41545 B12096.30;41635 B12096.66;41832 B12096.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10044 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3207695) 67108864, degreeTerms% "10044 1;10049 -1;19097 -1;20274 -1;21129 -1;21228 -1;27756 -1;28772 -1;31470 -1;31589 -1;27853 -1;29814 -1;33367 -1;33656 -1;33212 -1;37204 -1;39266 -1;39435 -1;32250 -1;32455 -1;33425 -1;33725 -1;38525 -1;38648 -1;39493 -1;39675 -1;39144 -1;40952 -1;41263 -1;41354 -1;40398 -1;41545 -1;41727 -1;41832 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10049 B12096.0;19097 B12096.1;20274 B12096.2;21129 B12096.3;21228 B12096.4;27756 B12096.73;28772 B12096.6;31470 B12096.7;31589 B12096.8;27853 B12096.9;29814 B12096.10;33367 B12096.11;33656 B12096.12;33212 B12096.13;37204 B12096.14;39266 B12096.15;39435 B12096.16;32250 B12096.17;32455 B12096.18;33425 B12096.19;33725 B12096.20;38525 B12096.74;38648 B12096.22;39493 B12096.23;39675 B12096.24;39144 B12096.25;40952 B12096.26;41263 B12096.27;41354 B12096.28;40398 B12096.29;41545 B12096.30;41727 B12096.31;41832 B12096.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10044 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3231449) 67108864, degreeTerms% "10044 1;10048 -1;19514 -1;20307 -1;21129 -1;21228 -1;28357 -1;28831 -1;31470 -1;31589 -1;32200 -1;32411 -1;33367 -1;33656 -1;38492 -1;38609 -1;39266 -1;39435 -1;29101 -1;29851 -1;33425 -1;33725 -1;37301 -1;37429 -1;39493 -1;39675 -1;40986 -1;41064 -1;41263 -1;41354 -1;41586 -1;41635 -1;41727 -1;41832 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10048 B12096.0;19514 B12096.33;20307 B12096.34;21129 B12096.3;21228 B12096.4;28357 B12096.35;28831 B12096.36;31470 B12096.7;31589 B12096.8;32200 B12096.37;32411 B12096.38;33367 B12096.11;33656 B12096.12;38492 B12096.39;38609 B12096.40;39266 B12096.15;39435 B12096.16;29101 B12096.41;29851 B12096.42;33425 B12096.19;33725 B12096.20;37301 B12096.43;37429 B12096.44;39493 B12096.23;39675 B12096.24;40986 B12096.64;41064 B12096.46;41263 B12096.27;41354 B12096.28;41586 B12096.67;41635 B12096.66;41727 B12096.31;41832 B12096.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10044 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2069657) 67108864, degreeTerms% "10044 1;10047 -1;22261 -1;24985 -1;27756 -1;28772 -1;28357 -1;28831 -1;31470 -1;31589 -1;23717 -1;32759 -1;33212 -1;37204 -1;38492 -1;38609 -1;39266 -1;39435 -1;28706 -1;35002 -1;38525 -1;38648 -1;37301 -1;37429 -1;39493 -1;39675 -1;33569 -1;39324 -1;40398 -1;41545 -1;41586 -1;41635 -1;41727 -1;41832 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10047 B12096.0;22261 B12096.49;24985 B12096.50;27756 B12096.73;28772 B12096.6;28357 B12096.35;28831 B12096.36;31470 B12096.7;31589 B12096.8;23717 B12096.51;32759 B12096.52;33212 B12096.13;37204 B12096.14;38492 B12096.39;38609 B12096.40;39266 B12096.15;39435 B12096.16;28706 B12096.53;35002 B12096.54;38525 B12096.74;38648 B12096.22;37301 B12096.43;37429 B12096.44;39493 B12096.23;39675 B12096.24;33569 B12096.55;39324 B12096.56;40398 B12096.29;41545 B12096.30;41586 B12096.67;41635 B12096.66;41727 B12096.31;41832 B12096.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10044 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-421493) 33554432, degreeTerms% "10044 1;10046 -1;22718 -1;27595 -1;27853 -1;29814 -1;32200 -1;32411 -1;33367 -1;33656 -1;23717 -1;32759 -1;33212 -1;37204 -1;38492 -1;38609 -1;39266 -1;39435 -1;31382 -1;38816 -1;39144 -1;40952 -1;40986 -1;41064 -1;41263 -1;41354 -1;33569 -1;39324 -1;40398 -1;41545 -1;41586 -1;41635 -1;41727 -1;41832 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10046 B12096.0;22718 B12096.57;27595 B12096.58;27853 B12096.9;29814 B12096.10;32200 B12096.37;32411 B12096.38;33367 B12096.11;33656 B12096.12;23717 B12096.51;32759 B12096.52;33212 B12096.13;37204 B12096.14;38492 B12096.39;38609 B12096.40;39266 B12096.15;39435 B12096.16;31382 B12096.68;38816 B12096.69;39144 B12096.25;40952 B12096.26;40986 B12096.64;41064 B12096.46;41263 B12096.27;41354 B12096.28;33569 B12096.55;39324 B12096.56;40398 B12096.29;41545 B12096.30;41586 B12096.67;41635 B12096.66;41727 B12096.31;41832 B12096.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10044 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-70073) 4194304, degreeTerms% "10044 1;10045 -1;26026 -1;27687 -1;32250 -1;32455 -1;29101 -1;29851 -1;33425 -1;33725 -1;28706 -1;35002 -1;38525 -1;38648 -1;37301 -1;37429 -1;39493 -1;39675 -1;31382 -1;38816 -1;39144 -1;40952 -1;40986 -1;41064 -1;41263 -1;41354 -1;33569 -1;39324 -1;40398 -1;41545 -1;41586 -1;41635 -1;41727 -1;41832 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10045 B12096.0;26026 B12096.61;27687 B12096.62;32250 B12096.17;32455 B12096.18;29101 B12096.41;29851 B12096.42;33425 B12096.19;33725 B12096.20;28706 B12096.53;35002 B12096.54;38525 B12096.74;38648 B12096.22;37301 B12096.43;37429 B12096.44;39493 B12096.23;39675 B12096.24;31382 B12096.68;38816 B12096.69;39144 B12096.25;40952 B12096.26;40986 B12096.64;41064 B12096.46;41263 B12096.27;41354 B12096.28;33569 B12096.55;39324 B12096.56;40398 B12096.29;41545 B12096.30;41586 B12096.67;41635 B12096.66;41727 B12096.31;41832 B12096.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10051 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-501897) 33554432, degreeTerms% "10051 1;10057 -1;18343 -1;20314 -1;20323 -1;21229 -1;25024 -1;28841 -1;28853 -1;31592 -1;27690 -1;29858 -1;32466 -1;33740 -1;35104 -1;37440 -1;38661 -1;39696 -1;27701 -1;32476 -1;29866 -1;33753 -1;35117 -1;38671 -1;37461 -1;39723 -1;40900 -1;41070 -1;41083 -1;41412 -1;41469 -1;41742 -1;41755 -1;41873 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10057 B12096.75;18343 B12096.76;20314 B12096.77;20323 B12096.78;21229 B12096.79;25024 B12096.80;28841 B12096.81;28853 B12096.82;31592 B12096.83;27690 B12096.84;29858 B12096.85;32466 B12096.86;33740 B12096.87;35104 B12096.88;37440 B12096.89;38661 B12096.90;39696 B12096.91;27701 B12096.92;32476 B12096.93;29866 B12096.94;33753 B12096.95;35117 B12096.96;38671 B12096.97;37461 B12096.98;39723 B12096.99;40900 B12096.100;41070 B12096.101;41083 B12096.102;41412 B12096.103;41469 B12096.104;41742 B12096.105;41755 B12096.106;41873 B12096.107"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10051 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-945747) 67108864, degreeTerms% "10051 1;10056 -1;19550 -1;20314 -1;21131 -1;21229 -1;28367 -1;28841 -1;31473 -1;31592 -1;29137 -1;29858 -1;33440 -1;33740 -1;37316 -1;37440 -1;39514 -1;39696 -1;32276 -1;32476 -1;33452 -1;33753 -1;38544 -1;38671 -1;39527 -1;39723 -1;40992 -1;41070 -1;41355 -1;41412 -1;41637 -1;41742 -1;41833 -1;41873 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10056 B12096.75;19550 B12096.108;20314 B12096.77;21131 B12096.109;21229 B12096.79;28367 B12096.110;28841 B12096.81;31473 B12096.111;31592 B12096.83;29137 B12096.112;29858 B12096.85;33440 B12096.113;33740 B12096.87;37316 B12096.114;37440 B12096.89;39514 B12096.115;39696 B12096.91;32276 B12096.116;32476 B12096.93;33452 B12096.117;33753 B12096.95;38544 B12096.118;38671 B12096.97;39527 B12096.119;39723 B12096.99;40992 B12096.120;41070 B12096.101;41355 B12096.121;41412 B12096.103;41637 B12096.122;41742 B12096.105;41833 B12096.123;41873 B12096.107"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10051 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-70595) 4194304, degreeTerms% "10051 1;10055 -1;19584 -1;20323 -1;21131 -1;21229 -1;28378 -1;28853 -1;31473 -1;31592 -1;32265 -1;32466 -1;33440 -1;33740 -1;38532 -1;38661 -1;39514 -1;39696 -1;29182 -1;29866 -1;33452 -1;33753 -1;37349 -1;37461 -1;39527 -1;39723 -1;41004 -1;41083 -1;41355 -1;41412 -1;41650 -1;41755 -1;41833 -1;41873 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10055 B12096.75;19584 B12096.124;20323 B12096.78;21131 B12096.109;21229 B12096.79;28378 B12096.125;28853 B12096.82;31473 B12096.111;31592 B12096.83;32265 B12096.126;32466 B12096.86;33440 B12096.113;33740 B12096.87;38532 B12096.127;38661 B12096.90;39514 B12096.115;39696 B12096.91;29182 B12096.128;29866 B12096.94;33452 B12096.117;33753 B12096.95;37349 B12096.129;37461 B12096.98;39527 B12096.119;39723 B12096.99;41004 B12096.130;41083 B12096.102;41355 B12096.121;41412 B12096.103;41650 B12096.131;41755 B12096.106;41833 B12096.123;41873 B12096.107"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10051 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-526211) 33554432, degreeTerms% "10051 1;10054 -1;24256 -1;25024 -1;28367 -1;28841 -1;28378 -1;28853 -1;31473 -1;31592 -1;32764 -1;35104 -1;37316 -1;37440 -1;38532 -1;38661 -1;39514 -1;39696 -1;32771 -1;35117 -1;38544 -1;38671 -1;37349 -1;37461 -1;39527 -1;39723 -1;41174 -1;41469 -1;41637 -1;41742 -1;41650 -1;41755 -1;41833 -1;41873 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10054 B12096.75;24256 B12096.132;25024 B12096.80;28367 B12096.110;28841 B12096.81;28378 B12096.125;28853 B12096.82;31473 B12096.111;31592 B12096.83;32764 B12096.133;35104 B12096.88;37316 B12096.114;37440 B12096.89;38532 B12096.127;38661 B12096.90;39514 B12096.115;39696 B12096.91;32771 B12096.134;35117 B12096.96;38544 B12096.118;38671 B12096.97;37349 B12096.129;37461 B12096.98;39527 B12096.119;39723 B12096.99;41174 B12096.135;41469 B12096.104;41637 B12096.122;41742 B12096.105;41650 B12096.131;41755 B12096.106;41833 B12096.123;41873 B12096.107"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10051 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-521781) 33554432, degreeTerms% "10051 1;10053 -1;26569 -1;27690 -1;29137 -1;29858 -1;32265 -1;32466 -1;33440 -1;33740 -1;32764 -1;35104 -1;37316 -1;37440 -1;38532 -1;38661 -1;39514 -1;39696 -1;38826 -1;40900 -1;40992 -1;41070 -1;41004 -1;41083 -1;41355 -1;41412 -1;41174 -1;41469 -1;41637 -1;41742 -1;41650 -1;41755 -1;41833 -1;41873 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10053 B12096.75;26569 B12096.136;27690 B12096.84;29137 B12096.112;29858 B12096.85;32265 B12096.126;32466 B12096.86;33440 B12096.113;33740 B12096.87;32764 B12096.133;35104 B12096.88;37316 B12096.114;37440 B12096.89;38532 B12096.127;38661 B12096.90;39514 B12096.115;39696 B12096.91;38826 B12096.137;40900 B12096.100;40992 B12096.120;41070 B12096.101;41004 B12096.130;41083 B12096.102;41355 B12096.121;41412 B12096.103;41174 B12096.135;41469 B12096.104;41637 B12096.122;41742 B12096.105;41650 B12096.131;41755 B12096.106;41833 B12096.123;41873 B12096.107"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12144
end
