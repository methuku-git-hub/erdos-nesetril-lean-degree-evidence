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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007
public import ENReplay.Keys.P039
public import ENReplay.Keys.P056
public import ENReplay.Keys.P075

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows15616

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13350 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-558627) 16777216, degreeTerms% "13350 1;13356 -1;22477 -1;23907 -1;25578 -1;33075 -1;28902 -1;33817 -1;35441 -1;39781 -1;28917 -1;33820 -1;35450 -1;39783 -1;38711 -1;40543 -1;44140 -1;44562 -1;32510 -1;44887 -1;35569 -1;45051 -1;41108 -1;45287 -1;41804 -1;45608 -1;41118 -1;45295 -1;41822 -1;45622 -1;45717 -1;46034 -1;46079 -1;46193 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13356 B15552.0;22477 B15552.61;23907 B15552.62;25578 B15552.2;33075 B15552.4;28902 B15552.34;33817 B15552.36;35441 B15552.6;39781 B15552.8;28917 B15552.50;33820 B15552.52;35450 B15552.10;39783 B15552.12;38711 B15552.38;40543 B15552.40;44140 B15552.14;44562 B15552.16;32510 B15552.58;44887 B15552.63;35569 B15552.18;45051 B15552.20;41108 B15552.42;45287 B15552.44;41804 B15552.22;45608 B15552.24;41118 B15552.65;45295 B15552.71;41822 B15552.26;45622 B15552.67;45717 B15552.46;46034 B15552.48;46079 B15552.30;46193 B15552.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13350 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-206383) 16777216, degreeTerms% "13350 1;13355 -1;23302 -1;23907 -1;31711 -1;33075 -1;31807 -1;33817 -1;39103 -1;39781 -1;31810 -1;33820 -1;39105 -1;39783 -1;39975 -1;40543 -1;44456 -1;44562 -1;43871 -1;44887 -1;44942 -1;45051 -1;45232 -1;45287 -1;45524 -1;45608 -1;45254 -1;45295 -1;45545 -1;45622 -1;45950 -1;46034 -1;46134 -1;46193 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13355 B15552.0;23302 B15552.68;23907 B15552.62;31711 B15552.72;33075 B15552.4;31807 B15552.35;33817 B15552.36;39103 B15552.7;39781 B15552.8;31810 B15552.51;33820 B15552.52;39105 B15552.11;39783 B15552.12;39975 B15552.39;40543 B15552.40;44456 B15552.15;44562 B15552.16;43871 B15552.59;44887 B15552.63;44942 B15552.73;45051 B15552.20;45232 B15552.43;45287 B15552.44;45524 B15552.23;45608 B15552.24;45254 B15552.55;45295 B15552.71;45545 B15552.27;45622 B15552.67;45950 B15552.47;46034 B15552.48;46134 B15552.31;46193 B15552.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13350 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1264279) 67108864, degreeTerms% "13350 1;13354 -1;24388 -1;25578 -1;31711 -1;33075 -1;32785 -1;35441 -1;39103 -1;39781 -1;32815 -1;35450 -1;39105 -1;39783 -1;44016 -1;44140 -1;44456 -1;44562 -1;32973 -1;35569 -1;44942 -1;45051 -1;41288 -1;41804 -1;45524 -1;45608 -1;41318 -1;41822 -1;45545 -1;45622 -1;45841 -1;46079 -1;46134 -1;46193 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13354 B15552.0;24388 B15552.1;25578 B15552.2;31711 B15552.72;33075 B15552.4;32785 B15552.5;35441 B15552.6;39103 B15552.7;39781 B15552.8;32815 B15552.9;35450 B15552.10;39105 B15552.11;39783 B15552.12;44016 B15552.13;44140 B15552.14;44456 B15552.15;44562 B15552.16;32973 B15552.17;35569 B15552.18;44942 B15552.73;45051 B15552.20;41288 B15552.21;41804 B15552.22;45524 B15552.23;45608 B15552.24;41318 B15552.25;41822 B15552.26;45545 B15552.27;45622 B15552.67;45841 B15552.29;46079 B15552.30;46134 B15552.31;46193 B15552.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13350 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1264033) 67108864, degreeTerms% "13350 1;13353 -1;26792 -1;28902 -1;31807 -1;33817 -1;32785 -1;35441 -1;39103 -1;39781 -1;38222 -1;38711 -1;39975 -1;40543 -1;44016 -1;44140 -1;44456 -1;44562 -1;38970 -1;41108 -1;45232 -1;45287 -1;41288 -1;41804 -1;45524 -1;45608 -1;45666 -1;45717 -1;45950 -1;46034 -1;45841 -1;46079 -1;46134 -1;46193 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13353 B15552.0;26792 B15552.33;28902 B15552.34;31807 B15552.35;33817 B15552.36;32785 B15552.5;35441 B15552.6;39103 B15552.7;39781 B15552.8;38222 B15552.37;38711 B15552.38;39975 B15552.39;40543 B15552.40;44016 B15552.13;44140 B15552.14;44456 B15552.15;44562 B15552.16;38970 B15552.41;41108 B15552.42;45232 B15552.43;45287 B15552.44;41288 B15552.21;41804 B15552.22;45524 B15552.23;45608 B15552.24;45666 B15552.45;45717 B15552.46;45950 B15552.47;46034 B15552.48;45841 B15552.29;46079 B15552.30;46134 B15552.31;46193 B15552.32"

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

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13350 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-118483) 8388608, degreeTerms% "13350 1;13352 -1;26837 -1;28917 -1;31810 -1;33820 -1;32815 -1;35450 -1;39105 -1;39783 -1;38222 -1;38711 -1;39975 -1;40543 -1;44016 -1;44140 -1;44456 -1;44562 -1;39010 -1;41118 -1;45254 -1;45295 -1;41318 -1;41822 -1;45545 -1;45622 -1;45666 -1;45717 -1;45950 -1;46034 -1;45841 -1;46079 -1;46134 -1;46193 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13352 B15552.0;26837 B15552.49;28917 B15552.50;31810 B15552.51;33820 B15552.52;32815 B15552.9;35450 B15552.10;39105 B15552.11;39783 B15552.12;38222 B15552.37;38711 B15552.38;39975 B15552.39;40543 B15552.40;44016 B15552.13;44140 B15552.14;44456 B15552.15;44562 B15552.16;39010 B15552.53;41118 B15552.65;45254 B15552.55;45295 B15552.71;41318 B15552.25;41822 B15552.26;45545 B15552.27;45622 B15552.67;45666 B15552.45;45717 B15552.46;45950 B15552.47;46034 B15552.48;45841 B15552.29;46079 B15552.30;46134 B15552.31;46193 B15552.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13350 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-245485) 16777216, degreeTerms% "13350 1;13351 -1;30905 -1;32510 -1;43871 -1;44887 -1;32973 -1;35569 -1;44942 -1;45051 -1;38970 -1;41108 -1;45232 -1;45287 -1;41288 -1;41804 -1;45524 -1;45608 -1;39010 -1;41118 -1;45254 -1;45295 -1;41318 -1;41822 -1;45545 -1;45622 -1;45666 -1;45717 -1;45950 -1;46034 -1;45841 -1;46079 -1;46134 -1;46193 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13351 B15552.0;30905 B15552.57;32510 B15552.58;43871 B15552.59;44887 B15552.63;32973 B15552.17;35569 B15552.18;44942 B15552.73;45051 B15552.20;38970 B15552.41;41108 B15552.42;45232 B15552.43;45287 B15552.44;41288 B15552.21;41804 B15552.22;45524 B15552.23;45608 B15552.24;39010 B15552.53;41118 B15552.65;45254 B15552.55;45295 B15552.71;41318 B15552.25;41822 B15552.26;45545 B15552.27;45622 B15552.67;45666 B15552.45;45717 B15552.46;45950 B15552.47;46034 B15552.48;45841 B15552.29;46079 B15552.30;46134 B15552.31;46193 B15552.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13357 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-554573) 67108864, degreeTerms% "13357 1;13362 -1;22478 -1;23908 -1;25584 -1;33077 -1;28907 -2;33818 -2;35453 -2;39785 -2;38710 -1;40542 -1;44141 -1;44563 -1;32512 -1;44888 -1;35578 -1;45060 -1;41117 -2;45294 -2;41829 -2;45624 -2;45726 -1;46035 -1;46088 -1;46194 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13362 B15552.0;22478 B15552.61;23908 B15552.62;25584 B15552.2;33077 B15552.4;28907 B15552.34;33818 B15552.36;35453 B15552.6;39785 B15552.8;28907 B15552.50;33818 B15552.52;35453 B15552.10;39785 B15552.12;38710 B15552.38;40542 B15552.40;44141 B15552.14;44563 B15552.16;32512 B15552.58;44888 B15552.63;35578 B15552.18;45060 B15552.20;41117 B15552.42;45294 B15552.44;41829 B15552.22;45624 B15552.24;41117 B15552.54;45294 B15552.66;41829 B15552.26;45624 B15552.67;45726 B15552.46;46035 B15552.48;46088 B15552.30;46194 B15552.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13357 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-542341) 67108864, degreeTerms% "13357 1;13361 -1;23303 -1;23908 -1;31715 -1;33077 -1;31808 -2;33818 -2;39107 -2;39785 -2;39974 -1;40542 -1;44458 -1;44563 -1;43872 -1;44888 -1;44960 -1;45060 -1;45245 -2;45294 -2;45554 -2;45624 -2;45951 -1;46035 -1;46135 -1;46194 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13361 B15552.0;23303 B15552.68;23908 B15552.62;31715 B15552.72;33077 B15552.4;31808 B15552.35;33818 B15552.36;39107 B15552.7;39785 B15552.8;31808 B15552.51;33818 B15552.52;39107 B15552.11;39785 B15552.12;39974 B15552.39;40542 B15552.40;44458 B15552.15;44563 B15552.16;43872 B15552.59;44888 B15552.63;44960 B15552.73;45060 B15552.20;45245 B15552.43;45294 B15552.44;45554 B15552.23;45624 B15552.24;45245 B15552.55;45294 B15552.66;45554 B15552.27;45624 B15552.67;45951 B15552.47;46035 B15552.48;46135 B15552.31;46194 B15552.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13357 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-926939) 67108864, degreeTerms% "13357 1;13360 -1;24410 -1;25584 -1;31715 -1;33077 -1;32836 -2;35453 -2;39107 -2;39785 -2;44018 -1;44141 -1;44458 -1;44563 -1;33004 -1;35578 -1;44960 -1;45060 -1;41351 -2;41829 -2;45554 -2;45624 -2;45879 -1;46088 -1;46135 -1;46194 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13360 B15552.0;24410 B15552.1;25584 B15552.2;31715 B15552.72;33077 B15552.4;32836 B15552.5;35453 B15552.6;39107 B15552.7;39785 B15552.8;32836 B15552.9;35453 B15552.10;39107 B15552.11;39785 B15552.12;44018 B15552.13;44141 B15552.14;44458 B15552.15;44563 B15552.16;33004 B15552.17;35578 B15552.18;44960 B15552.73;45060 B15552.20;41351 B15552.21;41829 B15552.22;45554 B15552.23;45624 B15552.24;41351 B15552.25;41829 B15552.26;45554 B15552.27;45624 B15552.67;45879 B15552.29;46088 B15552.30;46135 B15552.31;46194 B15552.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13357 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-492703) 67108864, degreeTerms% "13357 1;13359 -1;26801 -1;28907 -1;31808 -1;33818 -1;32836 -1;35453 -1;39107 -1;39785 -1;38221 -1;38710 -1;39974 -1;40542 -1;44018 -1;44141 -1;44458 -1;44563 -1;38980 -1;41117 -1;45245 -1;45294 -1;41351 -1;41829 -1;45554 -1;45624 -1;45681 -1;45726 -1;45951 -1;46035 -1;45879 -1;46088 -1;46135 -1;46194 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13359 B15552.69;26801 B15552.33;28907 B15552.34;31808 B15552.35;33818 B15552.36;32836 B15552.5;35453 B15552.6;39107 B15552.7;39785 B15552.8;38221 B15552.37;38710 B15552.38;39974 B15552.39;40542 B15552.40;44018 B15552.13;44141 B15552.14;44458 B15552.15;44563 B15552.16;38980 B15552.41;41117 B15552.42;45245 B15552.43;45294 B15552.44;41351 B15552.21;41829 B15552.22;45554 B15552.23;45624 B15552.24;45681 B15552.45;45726 B15552.46;45951 B15552.47;46035 B15552.48;45879 B15552.29;46088 B15552.30;46135 B15552.31;46194 B15552.32"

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

noncomputable def row10 : WeightedRow := ⟨mkRat (-492703) 67108864, degreeTerms% "13357 1;13359 -1;26801 -1;28907 -1;31808 -1;33818 -1;32836 -1;35453 -1;39107 -1;39785 -1;38221 -1;38710 -1;39974 -1;40542 -1;44018 -1;44141 -1;44458 -1;44563 -1;38980 -1;41117 -1;45245 -1;45294 -1;41351 -1;41829 -1;45554 -1;45624 -1;45681 -1;45726 -1;45951 -1;46035 -1;45879 -1;46088 -1;46135 -1;46194 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13357 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-552331) 67108864, degreeTerms% "13357 1;13358 -1;30907 -1;32512 -1;43872 -1;44888 -1;33004 -1;35578 -1;44960 -1;45060 -1;38980 -2;41117 -2;45245 -2;45294 -2;41351 -2;41829 -2;45554 -2;45624 -2;45681 -1;45726 -1;45951 -1;46035 -1;45879 -1;46088 -1;46135 -1;46194 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13358 B15552.0;30907 B15552.57;32512 B15552.58;43872 B15552.59;44888 B15552.63;33004 B15552.17;35578 B15552.18;44960 B15552.73;45060 B15552.20;38980 B15552.41;41117 B15552.42;45245 B15552.43;45294 B15552.44;41351 B15552.21;41829 B15552.22;45554 B15552.23;45624 B15552.24;38980 B15552.53;41117 B15552.54;45245 B15552.55;45294 B15552.66;41351 B15552.25;41829 B15552.26;45554 B15552.27;45624 B15552.67;45681 B15552.45;45726 B15552.46;45951 B15552.47;46035 B15552.48;45879 B15552.29;46088 B15552.30;46135 B15552.31;46194 B15552.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13363 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1113859) 67108864, degreeTerms% "13363 1;13369 -1;22479 -1;23909 -1;25575 -1;33078 -1;28898 -1;33821 -1;35437 -1;39786 -1;28918 -1;33830 -1;35446 -1;39795 -1;38716 -1;40546 -1;44142 -1;44567 -1;32517 -1;44883 -1;35566 -1;45046 -1;41105 -1;45283 -1;41797 -1;45600 -1;41115 -1;45292 -1;41818 -1;45619 -1;45713 -1;46036 -1;46075 -1;46195 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13369 B15552.0;22479 B15552.61;23909 B15552.62;25575 B15552.2;33078 B15552.4;28898 B15552.34;33821 B15552.36;35437 B15552.6;39786 B15552.8;28918 B15552.50;33830 B15552.52;35446 B15552.10;39795 B15552.12;38716 B15552.38;40546 B15552.40;44142 B15552.14;44567 B15552.16;32517 B15552.58;44883 B15552.60;35566 B15552.18;45046 B15552.20;41105 B15552.64;45283 B15552.44;41797 B15552.22;45600 B15552.24;41115 B15552.65;45292 B15552.71;41818 B15552.26;45619 B15552.67;45713 B15552.46;46036 B15552.48;46075 B15552.30;46195 B15552.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13363 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-668371) 33554432, degreeTerms% "13363 1;13368 -1;23324 -1;23909 -1;31720 -1;33078 -1;31837 -1;33821 -1;39108 -1;39786 -1;31846 -1;33830 -1;39117 -1;39795 -1;39998 -1;40546 -1;44463 -1;44567 -1;43917 -1;44883 -1;44933 -1;45046 -1;45226 -1;45283 -1;45516 -1;45600 -1;45252 -1;45292 -1;45540 -1;45619 -1;45952 -1;46036 -1;46136 -1;46195 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13368 B15552.0;23324 B15552.68;23909 B15552.62;31720 B15552.72;33078 B15552.4;31837 B15552.35;33821 B15552.36;39108 B15552.7;39786 B15552.8;31846 B15552.51;33830 B15552.52;39117 B15552.11;39795 B15552.12;39998 B15552.39;40546 B15552.40;44463 B15552.15;44567 B15552.16;43917 B15552.59;44883 B15552.60;44933 B15552.73;45046 B15552.20;45226 B15552.43;45283 B15552.44;45516 B15552.23;45600 B15552.24;45252 B15552.55;45292 B15552.71;45540 B15552.27;45619 B15552.67;45952 B15552.47;46036 B15552.48;46136 B15552.31;46195 B15552.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13363 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-232905) 16777216, degreeTerms% "13363 1;13367 -1;24381 -1;25575 -1;31720 -1;33078 -1;32774 -1;35437 -1;39108 -1;39786 -1;32807 -1;35446 -1;39117 -1;39795 -1;44020 -1;44142 -1;44463 -1;44567 -1;32968 -1;35566 -1;44933 -1;45046 -1;41277 -1;41797 -1;45516 -1;45600 -1;41310 -1;41818 -1;45540 -1;45619 -1;45833 -1;46075 -1;46136 -1;46195 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13367 B15552.0;24381 B15552.1;25575 B15552.2;31720 B15552.72;33078 B15552.4;32774 B15552.5;35437 B15552.6;39108 B15552.7;39786 B15552.8;32807 B15552.9;35446 B15552.10;39117 B15552.11;39795 B15552.12;44020 B15552.13;44142 B15552.14;44463 B15552.15;44567 B15552.16;32968 B15552.17;35566 B15552.18;44933 B15552.73;45046 B15552.20;41277 B15552.21;41797 B15552.22;45516 B15552.23;45600 B15552.24;41310 B15552.25;41818 B15552.26;45540 B15552.27;45619 B15552.67;45833 B15552.29;46075 B15552.30;46136 B15552.31;46195 B15552.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13363 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1042197) 67108864, degreeTerms% "13363 1;13366 -1;26784 -1;28898 -1;31837 -1;33821 -1;32774 -1;35437 -1;39108 -1;39786 -1;38227 -1;38716 -1;39998 -1;40546 -1;44020 -1;44142 -1;44463 -1;44567 -1;38966 -1;41105 -1;45226 -1;45283 -1;41277 -1;41797 -1;45516 -1;45600 -1;45662 -1;45713 -1;45952 -1;46036 -1;45833 -1;46075 -1;46136 -1;46195 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13366 B15552.0;26784 B15552.33;28898 B15552.34;31837 B15552.35;33821 B15552.36;32774 B15552.5;35437 B15552.6;39108 B15552.7;39786 B15552.8;38227 B15552.37;38716 B15552.38;39998 B15552.39;40546 B15552.40;44020 B15552.13;44142 B15552.14;44463 B15552.15;44567 B15552.16;38966 B15552.41;41105 B15552.64;45226 B15552.43;45283 B15552.44;41277 B15552.21;41797 B15552.22;45516 B15552.23;45600 B15552.24;45662 B15552.45;45713 B15552.46;45952 B15552.47;46036 B15552.48;45833 B15552.29;46075 B15552.30;46136 B15552.31;46195 B15552.32"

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

end EN.Certificate.ReplayDegreeRows.Rows15616
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15632

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13363 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-65093) 4194304, degreeTerms% "13363 1;13365 -1;26838 -1;28918 -1;31846 -1;33830 -1;32807 -1;35446 -1;39117 -1;39795 -1;38227 -1;38716 -1;39998 -1;40546 -1;44020 -1;44142 -1;44463 -1;44567 -1;39031 -1;41115 -1;45252 -1;45292 -1;41310 -1;41818 -1;45540 -1;45619 -1;45662 -1;45713 -1;45952 -1;46036 -1;45833 -1;46075 -1;46136 -1;46195 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13365 B15552.0;26838 B15552.49;28918 B15552.50;31846 B15552.51;33830 B15552.52;32807 B15552.9;35446 B15552.10;39117 B15552.11;39795 B15552.12;38227 B15552.37;38716 B15552.38;39998 B15552.39;40546 B15552.40;44020 B15552.13;44142 B15552.14;44463 B15552.15;44567 B15552.16;39031 B15552.53;41115 B15552.65;45252 B15552.55;45292 B15552.71;41310 B15552.25;41818 B15552.26;45540 B15552.27;45619 B15552.67;45662 B15552.45;45713 B15552.46;45952 B15552.47;46036 B15552.48;45833 B15552.29;46075 B15552.30;46136 B15552.31;46195 B15552.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13363 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1301927) 67108864, degreeTerms% "13363 1;13364 -1;30932 -1;32517 -1;43917 -1;44883 -1;32968 -1;35566 -1;44933 -1;45046 -1;38966 -1;41105 -1;45226 -1;45283 -1;41277 -1;41797 -1;45516 -1;45600 -1;39031 -1;41115 -1;45252 -1;45292 -1;41310 -1;41818 -1;45540 -1;45619 -1;45662 -1;45713 -1;45952 -1;46036 -1;45833 -1;46075 -1;46136 -1;46195 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13364 B15552.0;30932 B15552.57;32517 B15552.58;43917 B15552.59;44883 B15552.60;32968 B15552.17;35566 B15552.18;44933 B15552.73;45046 B15552.20;38966 B15552.41;41105 B15552.64;45226 B15552.43;45283 B15552.44;41277 B15552.21;41797 B15552.22;45516 B15552.23;45600 B15552.24;39031 B15552.53;41115 B15552.65;45252 B15552.55;45292 B15552.71;41310 B15552.25;41818 B15552.26;45540 B15552.27;45619 B15552.67;45662 B15552.45;45713 B15552.46;45952 B15552.47;46036 B15552.48;45833 B15552.29;46075 B15552.30;46136 B15552.31;46195 B15552.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13370 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1485303) 67108864, degreeTerms% "13370 1;13375 -1;22480 -1;23910 -1;25576 -1;33079 -1;28903 -2;33824 -2;35439 -2;39788 -2;38718 -1;40548 -1;44143 -1;44568 -1;32518 -1;44885 -1;35567 -1;45048 -1;41107 -2;45285 -2;41800 -2;45603 -2;45714 -1;46037 -1;46076 -1;46196 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13375 B15552.0;22480 B15552.61;23910 B15552.62;25576 B15552.2;33079 B15552.4;28903 B15552.34;33824 B15552.36;35439 B15552.6;39788 B15552.8;28903 B15552.50;33824 B15552.52;35439 B15552.10;39788 B15552.12;38718 B15552.38;40548 B15552.40;44143 B15552.14;44568 B15552.16;32518 B15552.58;44885 B15552.60;35567 B15552.18;45048 B15552.20;41107 B15552.64;45285 B15552.70;41800 B15552.22;45603 B15552.24;41107 B15552.65;45285 B15552.71;41800 B15552.26;45603 B15552.67;45714 B15552.46;46037 B15552.48;46076 B15552.30;46196 B15552.32"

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
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13370 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1794521) 67108864, degreeTerms% "13370 1;13374 -1;23325 -1;23910 -1;31721 -1;33079 -1;31840 -2;33824 -2;39110 -2;39788 -2;40000 -1;40548 -1;44464 -1;44568 -1;43918 -1;44885 -1;44936 -1;45048 -1;45230 -2;45285 -2;45519 -2;45603 -2;45953 -1;46037 -1;46137 -1;46196 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13374 B15552.0;23325 B15552.68;23910 B15552.62;31721 B15552.72;33079 B15552.4;31840 B15552.35;33824 B15552.36;39110 B15552.7;39788 B15552.8;31840 B15552.51;33824 B15552.52;39110 B15552.11;39788 B15552.12;40000 B15552.39;40548 B15552.40;44464 B15552.15;44568 B15552.16;43918 B15552.59;44885 B15552.60;44936 B15552.73;45048 B15552.20;45230 B15552.43;45285 B15552.70;45519 B15552.23;45603 B15552.24;45230 B15552.55;45285 B15552.71;45519 B15552.27;45603 B15552.67;45953 B15552.47;46037 B15552.48;46137 B15552.31;46196 B15552.32"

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
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13370 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1509053) 67108864, degreeTerms% "13370 1;13373 -1;24382 -1;25576 -1;31721 -1;33079 -1;32777 -2;35439 -2;39110 -2;39788 -2;44021 -1;44143 -1;44464 -1;44568 -1;32969 -1;35567 -1;44936 -1;45048 -1;41280 -2;41800 -2;45519 -2;45603 -2;45834 -1;46076 -1;46137 -1;46196 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13373 B15552.0;24382 B15552.1;25576 B15552.2;31721 B15552.72;33079 B15552.4;32777 B15552.5;35439 B15552.6;39110 B15552.7;39788 B15552.8;32777 B15552.9;35439 B15552.10;39110 B15552.11;39788 B15552.12;44021 B15552.13;44143 B15552.14;44464 B15552.15;44568 B15552.16;32969 B15552.17;35567 B15552.18;44936 B15552.73;45048 B15552.20;41280 B15552.21;41800 B15552.22;45519 B15552.23;45603 B15552.24;41280 B15552.25;41800 B15552.26;45519 B15552.27;45603 B15552.67;45834 B15552.29;46076 B15552.30;46137 B15552.31;46196 B15552.32"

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
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13370 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1048187) 67108864, degreeTerms% "13370 1;13372 -1;26793 -1;28903 -1;31840 -1;33824 -1;32777 -1;35439 -1;39110 -1;39788 -1;38229 -1;38718 -1;40000 -1;40548 -1;44021 -1;44143 -1;44464 -1;44568 -1;38976 -1;41107 -1;45230 -1;45285 -1;41280 -1;41800 -1;45519 -1;45603 -1;45663 -1;45714 -1;45953 -1;46037 -1;45834 -1;46076 -1;46137 -1;46196 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13372 B15552.69;26793 B15552.33;28903 B15552.34;31840 B15552.35;33824 B15552.36;32777 B15552.5;35439 B15552.6;39110 B15552.7;39788 B15552.8;38229 B15552.37;38718 B15552.38;40000 B15552.39;40548 B15552.40;44021 B15552.13;44143 B15552.14;44464 B15552.15;44568 B15552.16;38976 B15552.41;41107 B15552.64;45230 B15552.43;45285 B15552.70;41280 B15552.21;41800 B15552.22;45519 B15552.23;45603 B15552.24;45663 B15552.45;45714 B15552.46;45953 B15552.47;46037 B15552.48;45834 B15552.29;46076 B15552.30;46137 B15552.31;46196 B15552.32"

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

noncomputable def row6 : WeightedRow := ⟨mkRat (-1048187) 67108864, degreeTerms% "13370 1;13372 -1;26793 -1;28903 -1;31840 -1;33824 -1;32777 -1;35439 -1;39110 -1;39788 -1;38229 -1;38718 -1;40000 -1;40548 -1;44021 -1;44143 -1;44464 -1;44568 -1;38976 -1;41107 -1;45230 -1;45285 -1;41280 -1;41800 -1;45519 -1;45603 -1;45663 -1;45714 -1;45953 -1;46037 -1;45834 -1;46076 -1;46137 -1;46196 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13370 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-390463) 16777216, degreeTerms% "13370 1;13371 -1;30933 -1;32518 -1;43918 -1;44885 -1;32969 -1;35567 -1;44936 -1;45048 -1;38976 -2;41107 -2;45230 -2;45285 -2;41280 -2;41800 -2;45519 -2;45603 -2;45663 -1;45714 -1;45953 -1;46037 -1;45834 -1;46076 -1;46137 -1;46196 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13371 B15552.0;30933 B15552.57;32518 B15552.58;43918 B15552.59;44885 B15552.60;32969 B15552.17;35567 B15552.18;44936 B15552.73;45048 B15552.20;38976 B15552.41;41107 B15552.64;45230 B15552.43;45285 B15552.70;41280 B15552.21;41800 B15552.22;45519 B15552.23;45603 B15552.24;38976 B15552.53;41107 B15552.65;45230 B15552.55;45285 B15552.71;41280 B15552.25;41800 B15552.26;45519 B15552.27;45603 B15552.67;45663 B15552.45;45714 B15552.46;45953 B15552.47;46037 B15552.48;45834 B15552.29;46076 B15552.30;46137 B15552.31;46196 B15552.32"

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
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13376 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-410759) 33554432, degreeTerms% "13376 1;13382 -1;22481 -1;23911 -1;25579 -1;33081 -1;28899 -1;33822 -1;35440 -1;39790 -1;28908 -1;33827 -1;35448 -1;39797 -1;38714 -1;40545 -1;44144 -1;44571 -1;32520 -1;44886 -1;35570 -1;45049 -1;41107 -1;45285 -1;41802 -1;45605 -1;41116 -1;45293 -1;41820 -1;45620 -1;45720 -1;46038 -1;46082 -1;46197 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13382 B15552.0;22481 B15552.61;23911 B15552.62;25579 B15552.2;33081 B15552.4;28899 B15552.34;33822 B15552.36;35440 B15552.6;39790 B15552.8;28908 B15552.50;33827 B15552.52;35448 B15552.10;39797 B15552.12;38714 B15552.38;40545 B15552.40;44144 B15552.14;44571 B15552.16;32520 B15552.58;44886 B15552.60;35570 B15552.18;45049 B15552.20;41107 B15552.42;45285 B15552.44;41802 B15552.22;45605 B15552.24;41116 B15552.65;45293 B15552.66;41820 B15552.26;45620 B15552.67;45720 B15552.46;46038 B15552.48;46082 B15552.30;46197 B15552.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13376 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-257797) 8388608, degreeTerms% "13376 1;13381 -1;23326 -1;23911 -1;31726 -1;33081 -1;31838 -1;33822 -1;39112 -1;39790 -1;31843 -1;33827 -1;39119 -1;39797 -1;39996 -1;40545 -1;44467 -1;44571 -1;43919 -1;44886 -1;44941 -1;45049 -1;45228 -1;45285 -1;45521 -1;45605 -1;45243 -1;45293 -1;45542 -1;45620 -1;45954 -1;46038 -1;46138 -1;46197 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13381 B15552.0;23326 B15552.68;23911 B15552.62;31726 B15552.72;33081 B15552.4;31838 B15552.35;33822 B15552.36;39112 B15552.7;39790 B15552.8;31843 B15552.51;33827 B15552.52;39119 B15552.11;39797 B15552.12;39996 B15552.39;40545 B15552.40;44467 B15552.15;44571 B15552.16;43919 B15552.59;44886 B15552.60;44941 B15552.73;45049 B15552.20;45228 B15552.43;45285 B15552.44;45521 B15552.23;45605 B15552.24;45243 B15552.55;45293 B15552.66;45542 B15552.27;45620 B15552.67;45954 B15552.47;46038 B15552.48;46138 B15552.31;46197 B15552.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13376 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1540943) 67108864, degreeTerms% "13376 1;13380 -1;24389 -1;25579 -1;31726 -1;33081 -1;32780 -1;35440 -1;39112 -1;39790 -1;32810 -1;35448 -1;39119 -1;39797 -1;44023 -1;44144 -1;44467 -1;44571 -1;32978 -1;35570 -1;44941 -1;45049 -1;41286 -1;41802 -1;45521 -1;45605 -1;41316 -1;41820 -1;45542 -1;45620 -1;45844 -1;46082 -1;46138 -1;46197 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13380 B15552.0;24389 B15552.1;25579 B15552.2;31726 B15552.72;33081 B15552.4;32780 B15552.5;35440 B15552.6;39112 B15552.7;39790 B15552.8;32810 B15552.9;35448 B15552.10;39119 B15552.11;39797 B15552.12;44023 B15552.13;44144 B15552.14;44467 B15552.15;44571 B15552.16;32978 B15552.17;35570 B15552.18;44941 B15552.73;45049 B15552.20;41286 B15552.21;41802 B15552.22;45521 B15552.23;45605 B15552.24;41316 B15552.25;41820 B15552.26;45542 B15552.27;45620 B15552.67;45844 B15552.29;46082 B15552.30;46138 B15552.31;46197 B15552.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13376 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-558211) 33554432, degreeTerms% "13376 1;13379 -1;26785 -1;28899 -1;31838 -1;33822 -1;32780 -1;35440 -1;39112 -1;39790 -1;38225 -1;38714 -1;39996 -1;40545 -1;44023 -1;44144 -1;44467 -1;44571 -1;38967 -1;41107 -1;45228 -1;45285 -1;41286 -1;41802 -1;45521 -1;45605 -1;45669 -1;45720 -1;45954 -1;46038 -1;45844 -1;46082 -1;46138 -1;46197 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13379 B15552.0;26785 B15552.33;28899 B15552.34;31838 B15552.35;33822 B15552.36;32780 B15552.5;35440 B15552.6;39112 B15552.7;39790 B15552.8;38225 B15552.37;38714 B15552.38;39996 B15552.39;40545 B15552.40;44023 B15552.13;44144 B15552.14;44467 B15552.15;44571 B15552.16;38967 B15552.41;41107 B15552.42;45228 B15552.43;45285 B15552.44;41286 B15552.21;41802 B15552.22;45521 B15552.23;45605 B15552.24;45669 B15552.45;45720 B15552.46;45954 B15552.47;46038 B15552.48;45844 B15552.29;46082 B15552.30;46138 B15552.31;46197 B15552.32"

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

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13376 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2004471) 67108864, degreeTerms% "13376 1;13378 -1;26802 -1;28908 -1;31843 -1;33827 -1;32810 -1;35448 -1;39119 -1;39797 -1;38225 -1;38714 -1;39996 -1;40545 -1;44023 -1;44144 -1;44467 -1;44571 -1;38986 -1;41116 -1;45243 -1;45293 -1;41316 -1;41820 -1;45542 -1;45620 -1;45669 -1;45720 -1;45954 -1;46038 -1;45844 -1;46082 -1;46138 -1;46197 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13378 B15552.0;26802 B15552.49;28908 B15552.50;31843 B15552.51;33827 B15552.52;32810 B15552.9;35448 B15552.10;39119 B15552.11;39797 B15552.12;38225 B15552.37;38714 B15552.38;39996 B15552.39;40545 B15552.40;44023 B15552.13;44144 B15552.14;44467 B15552.15;44571 B15552.16;38986 B15552.53;41116 B15552.65;45243 B15552.55;45293 B15552.66;41316 B15552.25;41820 B15552.26;45542 B15552.27;45620 B15552.67;45669 B15552.45;45720 B15552.46;45954 B15552.47;46038 B15552.48;45844 B15552.29;46082 B15552.30;46138 B15552.31;46197 B15552.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (2, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13376 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-486869) 33554432, degreeTerms% "13376 1;13377 -1;30935 -1;32520 -1;43919 -1;44886 -1;32978 -1;35570 -1;44941 -1;45049 -1;38967 -1;41107 -1;45228 -1;45285 -1;41286 -1;41802 -1;45521 -1;45605 -1;38986 -1;41116 -1;45243 -1;45293 -1;41316 -1;41820 -1;45542 -1;45620 -1;45669 -1;45720 -1;45954 -1;46038 -1;45844 -1;46082 -1;46138 -1;46197 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13377 B15552.0;30935 B15552.57;32520 B15552.58;43919 B15552.59;44886 B15552.60;32978 B15552.17;35570 B15552.18;44941 B15552.73;45049 B15552.20;38967 B15552.41;41107 B15552.42;45228 B15552.43;45285 B15552.44;41286 B15552.21;41802 B15552.22;45521 B15552.23;45605 B15552.24;38986 B15552.53;41116 B15552.65;45243 B15552.55;45293 B15552.66;41316 B15552.25;41820 B15552.26;45542 B15552.27;45620 B15552.67;45669 B15552.45;45720 B15552.46;45954 B15552.47;46038 B15552.48;45844 B15552.29;46082 B15552.30;46138 B15552.31;46197 B15552.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13383 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1344865) 67108864, degreeTerms% "13383 1;13388 -1;22482 -1;23912 -1;25585 -1;33084 -1;28904 -2;33825 -2;35451 -2;39800 -2;38713 -1;40544 -1;44146 -1;44572 -1;32523 -1;44891 -1;35579 -1;45058 -1;41115 -2;45292 -2;41827 -2;45623 -2;45727 -1;46039 -1;46089 -1;46198 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13388 B15552.0;22482 B15552.61;23912 B15552.62;25585 B15552.2;33084 B15552.4;28904 B15552.34;33825 B15552.36;35451 B15552.6;39800 B15552.8;28904 B15552.50;33825 B15552.52;35451 B15552.10;39800 B15552.12;38713 B15552.38;40544 B15552.40;44146 B15552.14;44572 B15552.16;32523 B15552.58;44891 B15552.60;35579 B15552.18;45058 B15552.20;41115 B15552.42;45292 B15552.44;41827 B15552.22;45623 B15552.24;41115 B15552.54;45292 B15552.66;41827 B15552.26;45623 B15552.67;45727 B15552.46;46039 B15552.48;46089 B15552.30;46198 B15552.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13383 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-750485) 33554432, degreeTerms% "13383 1;13387 -1;23327 -1;23912 -1;31730 -1;33084 -1;31841 -2;33825 -2;39122 -2;39800 -2;39995 -1;40544 -1;44471 -1;44572 -1;43920 -1;44891 -1;44959 -1;45058 -1;45241 -2;45292 -2;45551 -2;45623 -2;45955 -1;46039 -1;46139 -1;46198 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13387 B15552.0;23327 B15552.68;23912 B15552.62;31730 B15552.3;33084 B15552.4;31841 B15552.35;33825 B15552.36;39122 B15552.7;39800 B15552.8;31841 B15552.51;33825 B15552.52;39122 B15552.11;39800 B15552.12;39995 B15552.39;40544 B15552.40;44471 B15552.15;44572 B15552.16;43920 B15552.59;44891 B15552.60;44959 B15552.19;45058 B15552.20;45241 B15552.43;45292 B15552.44;45551 B15552.23;45623 B15552.24;45241 B15552.55;45292 B15552.66;45551 B15552.27;45623 B15552.67;45955 B15552.47;46039 B15552.48;46139 B15552.31;46198 B15552.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15632
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15648

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13383 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1059103) 67108864, degreeTerms% "13383 1;13386 -1;24411 -1;25585 -1;31730 -1;33084 -1;32831 -2;35451 -2;39122 -2;39800 -2;44029 -1;44146 -1;44471 -1;44572 -1;33015 -1;35579 -1;44959 -1;45058 -1;41349 -2;41827 -2;45551 -2;45623 -2;45883 -1;46089 -1;46139 -1;46198 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13386 B15552.0;24411 B15552.1;25585 B15552.2;31730 B15552.3;33084 B15552.4;32831 B15552.5;35451 B15552.6;39122 B15552.7;39800 B15552.8;32831 B15552.9;35451 B15552.10;39122 B15552.11;39800 B15552.12;44029 B15552.13;44146 B15552.14;44471 B15552.15;44572 B15552.16;33015 B15552.17;35579 B15552.18;44959 B15552.19;45058 B15552.20;41349 B15552.21;41827 B15552.22;45551 B15552.23;45623 B15552.24;41349 B15552.25;41827 B15552.26;45551 B15552.27;45623 B15552.67;45883 B15552.29;46089 B15552.30;46139 B15552.31;46198 B15552.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13383 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-29051) 2097152, degreeTerms% "13383 1;13385 -1;26794 -1;28904 -1;31841 -1;33825 -1;32831 -1;35451 -1;39122 -1;39800 -1;38224 -1;38713 -1;39995 -1;40544 -1;44029 -1;44146 -1;44471 -1;44572 -1;38977 -1;41115 -1;45241 -1;45292 -1;41349 -1;41827 -1;45551 -1;45623 -1;45685 -1;45727 -1;45955 -1;46039 -1;45883 -1;46089 -1;46139 -1;46198 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13385 B15552.69;26794 B15552.33;28904 B15552.34;31841 B15552.35;33825 B15552.36;32831 B15552.5;35451 B15552.6;39122 B15552.7;39800 B15552.8;38224 B15552.37;38713 B15552.38;39995 B15552.39;40544 B15552.40;44029 B15552.13;44146 B15552.14;44471 B15552.15;44572 B15552.16;38977 B15552.41;41115 B15552.42;45241 B15552.43;45292 B15552.44;41349 B15552.21;41827 B15552.22;45551 B15552.23;45623 B15552.24;45685 B15552.45;45727 B15552.46;45955 B15552.47;46039 B15552.48;45883 B15552.29;46089 B15552.30;46139 B15552.31;46198 B15552.32"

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

noncomputable def row2 : WeightedRow := ⟨mkRat (-29051) 2097152, degreeTerms% "13383 1;13385 -1;26794 -1;28904 -1;31841 -1;33825 -1;32831 -1;35451 -1;39122 -1;39800 -1;38224 -1;38713 -1;39995 -1;40544 -1;44029 -1;44146 -1;44471 -1;44572 -1;38977 -1;41115 -1;45241 -1;45292 -1;41349 -1;41827 -1;45551 -1;45623 -1;45685 -1;45727 -1;45955 -1;46039 -1;45883 -1;46089 -1;46139 -1;46198 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13383 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-548677) 33554432, degreeTerms% "13383 1;13384 -1;30938 -1;32523 -1;43920 -1;44891 -1;33015 -1;35579 -1;44959 -1;45058 -1;38977 -2;41115 -2;45241 -2;45292 -2;41349 -2;41827 -2;45551 -2;45623 -2;45685 -1;45727 -1;45955 -1;46039 -1;45883 -1;46089 -1;46139 -1;46198 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13384 B15552.0;30938 B15552.57;32523 B15552.58;43920 B15552.59;44891 B15552.60;33015 B15552.17;35579 B15552.18;44959 B15552.19;45058 B15552.20;38977 B15552.41;41115 B15552.42;45241 B15552.43;45292 B15552.44;41349 B15552.21;41827 B15552.22;45551 B15552.23;45623 B15552.24;38977 B15552.53;41115 B15552.54;45241 B15552.55;45292 B15552.66;41349 B15552.25;41827 B15552.26;45551 B15552.27;45623 B15552.67;45685 B15552.45;45727 B15552.46;45955 B15552.47;46039 B15552.48;45883 B15552.29;46089 B15552.30;46139 B15552.31;46198 B15552.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13389 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-457945) 67108864, degreeTerms% "13389 1;13393 -1;22843 -1;23932 -1;29046 -2;33877 -2;33922 -1;39801 -1;31541 -1;34422 -1;39345 -2;40584 -2;44229 -1;44573 -1;38202 -1;44169 -1;39426 -2;44281 -2;40619 -1;44592 -1;45625 -1;45728 -1;46225 -2;46298 -2;46326 -1;46351 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13393 B15552.76;22843 B15552.77;23932 B15552.78;29046 B15552.79;33877 B15552.80;29046 B15552.81;33877 B15552.82;33922 B15552.83;39801 B15552.84;31541 B15552.85;34422 B15552.86;39345 B15552.87;40584 B15552.88;39345 B15552.89;40584 B15552.90;44229 B15552.91;44573 B15552.92;38202 B15552.93;44169 B15552.94;39426 B15552.95;44281 B15552.96;39426 B15552.97;44281 B15552.98;40619 B15552.99;44592 B15552.100;45625 B15552.101;45728 B15552.102;46225 B15552.103;46298 B15552.104;46225 B15552.105;46298 B15552.106;46326 B15552.107;46351 B15552.108"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-457945) 67108864, degreeTerms% "13389 1;13393 -1;22843 -1;23932 -1;29046 -2;33877 -2;33922 -1;39801 -1;31541 -1;34422 -1;39345 -2;40584 -2;44229 -1;44573 -1;38202 -1;44169 -1;39426 -2;44281 -2;40619 -1;44592 -1;45625 -1;45728 -1;46225 -2;46298 -2;46326 -1;46351 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13389 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-91257) 33554432, degreeTerms% "13389 1;13392 -1;22881 -1;29046 -2;33877 -1;23952 -1;33922 -2;39801 -1;38224 -1;39345 -2;40584 -1;44148 -1;44229 -2;44573 -1;31591 -1;39426 -2;44281 -1;34459 -1;40619 -2;44592 -1;45685 -1;46225 -2;46298 -1;45773 -1;46326 -2;46351 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13392 B15552.109;22881 B15552.110;29046 B15552.79;29046 B15552.111;33877 B15552.80;23952 B15552.112;33922 B15552.83;33922 B15552.113;39801 B15552.84;38224 B15552.114;39345 B15552.87;39345 B15552.115;40584 B15552.88;44148 B15552.116;44229 B15552.91;44229 B15552.117;44573 B15552.92;31591 B15552.118;39426 B15552.95;39426 B15552.119;44281 B15552.96;34459 B15552.120;40619 B15552.99;40619 B15552.121;44592 B15552.100;45685 B15552.122;46225 B15552.103;46225 B15552.123;46298 B15552.104;45773 B15552.124;46326 B15552.107;46326 B15552.125;46351 B15552.108"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-91257) 33554432, degreeTerms% "13389 1;13392 -1;22881 -1;29046 -2;33877 -1;23952 -1;33922 -2;39801 -1;38224 -1;39345 -2;40584 -1;44148 -1;44229 -2;44573 -1;31591 -1;39426 -2;44281 -1;34459 -1;40619 -2;44592 -1;45685 -1;46225 -2;46298 -1;45773 -1;46326 -2;46351 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13389 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-621675) 67108864, degreeTerms% "13389 1;13391 -1;30761 -1;31541 -2;34422 -1;38224 -2;39345 -4;40584 -2;44148 -1;44229 -2;44573 -1;44308 -1;45625 -2;45728 -1;45685 -2;46225 -4;46298 -2;45773 -1;46326 -2;46351 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13391 B15552.126;30761 B15552.127;31541 B15552.85;31541 B15552.128;34422 B15552.86;38224 B15552.114;39345 B15552.87;39345 B15552.115;40584 B15552.88;38224 B15552.129;39345 B15552.89;39345 B15552.130;40584 B15552.90;44148 B15552.116;44229 B15552.91;44229 B15552.117;44573 B15552.92;44308 B15552.131;45625 B15552.101;45625 B15552.132;45728 B15552.102;45685 B15552.122;46225 B15552.103;46225 B15552.123;46298 B15552.104;45685 B15552.133;46225 B15552.105;46225 B15552.134;46298 B15552.106;45773 B15552.124;46326 B15552.107;46326 B15552.125;46351 B15552.108"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13389 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-6637) 33554432, degreeTerms% "13389 1;13390 -1;30775 -1;38202 -2;44169 -1;31591 -2;39426 -4;44281 -2;34459 -1;40619 -2;44592 -1;44308 -1;45625 -2;45728 -1;45685 -2;46225 -4;46298 -2;45773 -1;46326 -2;46351 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13390 B15552.126;30775 B15552.135;38202 B15552.93;38202 B15552.136;44169 B15552.94;31591 B15552.118;39426 B15552.95;39426 B15552.119;44281 B15552.96;31591 B15552.137;39426 B15552.97;39426 B15552.138;44281 B15552.98;34459 B15552.120;40619 B15552.99;40619 B15552.121;44592 B15552.100;44308 B15552.131;45625 B15552.101;45625 B15552.132;45728 B15552.102;45685 B15552.122;46225 B15552.103;46225 B15552.123;46298 B15552.104;45685 B15552.133;46225 B15552.105;46225 B15552.134;46298 B15552.106;45773 B15552.124;46326 B15552.107;46326 B15552.125;46351 B15552.108"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13394 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1325759) 67108864, degreeTerms% "13394 1;13400 -1;22844 -1;23933 -1;29040 -1;33878 -1;29047 -1;33879 -1;33894 -1;39802 -1;31542 -1;34423 -1;39346 -1;40585 -1;39347 -1;40586 -1;44230 -1;44574 -1;38193 -1;44160 -1;39366 -1;44246 -1;39404 -1;44270 -1;40598 -1;44584 -1;45627 -1;45730 -1;46226 -1;46299 -1;46227 -1;46300 -1;46311 -1;46352 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13400 B15552.126;22844 B15552.77;23933 B15552.78;29040 B15552.79;33878 B15552.80;29047 B15552.81;33879 B15552.82;33894 B15552.83;39802 B15552.84;31542 B15552.85;34423 B15552.86;39346 B15552.87;40585 B15552.88;39347 B15552.89;40586 B15552.90;44230 B15552.91;44574 B15552.92;38193 B15552.93;44160 B15552.94;39366 B15552.95;44246 B15552.96;39404 B15552.97;44270 B15552.98;40598 B15552.99;44584 B15552.100;45627 B15552.101;45730 B15552.102;46226 B15552.103;46299 B15552.104;46227 B15552.105;46300 B15552.106;46311 B15552.107;46352 B15552.108"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13394 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-725213) 33554432, degreeTerms% "13394 1;13399 -1;22847 -1;23933 -1;29050 -1;33878 -1;29054 -1;33879 -1;33904 -1;39802 -1;31545 -1;34423 -1;39350 -1;40585 -1;39351 -1;40586 -1;44233 -1;44574 -1;38207 -1;44160 -1;39377 -1;44246 -1;39411 -1;44270 -1;40607 -1;44584 -1;45629 -1;45730 -1;46229 -1;46299 -1;46230 -1;46300 -1;46318 -1;46352 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13399 B15552.126;22847 B15552.139;23933 B15552.78;29050 B15552.111;33878 B15552.80;29054 B15552.140;33879 B15552.82;33904 B15552.113;39802 B15552.84;31545 B15552.128;34423 B15552.86;39350 B15552.115;40585 B15552.88;39351 B15552.130;40586 B15552.90;44233 B15552.117;44574 B15552.92;38207 B15552.136;44160 B15552.94;39377 B15552.119;44246 B15552.96;39411 B15552.138;44270 B15552.98;40607 B15552.121;44584 B15552.100;45629 B15552.132;45730 B15552.102;46229 B15552.123;46299 B15552.104;46230 B15552.134;46300 B15552.106;46318 B15552.125;46352 B15552.108"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13394 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-303549) 16777216, degreeTerms% "13394 1;13398 -1;22858 -1;29040 -1;29050 -1;33878 -1;23943 -1;33894 -1;33904 -1;39802 -1;38197 -1;39346 -1;39350 -1;40585 -1;44149 -1;44230 -1;44233 -1;44574 -1;31560 -1;39366 -1;39377 -1;44246 -1;34440 -1;40598 -1;40607 -1;44584 -1;45654 -1;46226 -1;46229 -1;46299 -1;45756 -1;46311 -1;46318 -1;46352 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13398 B15552.126;22858 B15552.110;29040 B15552.79;29050 B15552.111;33878 B15552.80;23943 B15552.112;33894 B15552.83;33904 B15552.113;39802 B15552.84;38197 B15552.114;39346 B15552.87;39350 B15552.115;40585 B15552.88;44149 B15552.116;44230 B15552.91;44233 B15552.117;44574 B15552.92;31560 B15552.118;39366 B15552.95;39377 B15552.119;44246 B15552.96;34440 B15552.120;40598 B15552.99;40607 B15552.121;44584 B15552.100;45654 B15552.122;46226 B15552.103;46229 B15552.123;46299 B15552.104;45756 B15552.124;46311 B15552.107;46318 B15552.125;46352 B15552.108"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13394 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-659309) 33554432, degreeTerms% "13394 1;13397 -1;22875 -1;29047 -1;29054 -1;33879 -1;23943 -1;33894 -1;33904 -1;39802 -1;38225 -1;39347 -1;39351 -1;40586 -1;44149 -1;44230 -1;44233 -1;44574 -1;31580 -1;39404 -1;39411 -1;44270 -1;34440 -1;40598 -1;40607 -1;44584 -1;45669 -1;46227 -1;46230 -1;46300 -1;45756 -1;46311 -1;46318 -1;46352 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13397 B15552.126;22875 B15552.141;29047 B15552.81;29054 B15552.140;33879 B15552.82;23943 B15552.112;33894 B15552.83;33904 B15552.113;39802 B15552.84;38225 B15552.129;39347 B15552.89;39351 B15552.130;40586 B15552.90;44149 B15552.116;44230 B15552.91;44233 B15552.117;44574 B15552.92;31580 B15552.137;39404 B15552.97;39411 B15552.138;44270 B15552.98;34440 B15552.120;40598 B15552.99;40607 B15552.121;44584 B15552.100;45669 B15552.133;46227 B15552.105;46230 B15552.134;46300 B15552.106;45756 B15552.124;46311 B15552.107;46318 B15552.125;46352 B15552.108"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13394 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-851223) 67108864, degreeTerms% "13394 1;13396 -1;30762 -1;31542 -1;31545 -1;34423 -1;38197 -1;39346 -1;39350 -1;40585 -1;38225 -1;39347 -1;39351 -1;40586 -1;44149 -1;44230 -1;44233 -1;44574 -1;44309 -1;45627 -1;45629 -1;45730 -1;45654 -1;46226 -1;46229 -1;46299 -1;45669 -1;46227 -1;46230 -1;46300 -1;45756 -1;46311 -1;46318 -1;46352 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13396 B15552.126;30762 B15552.127;31542 B15552.85;31545 B15552.128;34423 B15552.86;38197 B15552.114;39346 B15552.87;39350 B15552.115;40585 B15552.88;38225 B15552.129;39347 B15552.89;39351 B15552.130;40586 B15552.90;44149 B15552.116;44230 B15552.91;44233 B15552.117;44574 B15552.92;44309 B15552.131;45627 B15552.101;45629 B15552.132;45730 B15552.102;45654 B15552.122;46226 B15552.103;46229 B15552.123;46299 B15552.104;45669 B15552.133;46227 B15552.105;46230 B15552.134;46300 B15552.106;45756 B15552.124;46311 B15552.107;46318 B15552.125;46352 B15552.108"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13394 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-189033) 8388608, degreeTerms% "13394 1;13395 -1;30771 -1;38193 -1;38207 -1;44160 -1;31560 -1;39366 -1;39377 -1;44246 -1;31580 -1;39404 -1;39411 -1;44270 -1;34440 -1;40598 -1;40607 -1;44584 -1;44309 -1;45627 -1;45629 -1;45730 -1;45654 -1;46226 -1;46229 -1;46299 -1;45669 -1;46227 -1;46230 -1;46300 -1;45756 -1;46311 -1;46318 -1;46352 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13395 B15552.126;30771 B15552.135;38193 B15552.93;38207 B15552.136;44160 B15552.94;31560 B15552.118;39366 B15552.95;39377 B15552.119;44246 B15552.96;31580 B15552.137;39404 B15552.97;39411 B15552.138;44270 B15552.98;34440 B15552.120;40598 B15552.99;40607 B15552.121;44584 B15552.100;44309 B15552.131;45627 B15552.101;45629 B15552.132;45730 B15552.102;45654 B15552.122;46226 B15552.103;46229 B15552.123;46299 B15552.104;45669 B15552.133;46227 B15552.105;46230 B15552.134;46300 B15552.106;45756 B15552.124;46311 B15552.107;46318 B15552.125;46352 B15552.108"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15648
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15664

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13401 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-105317) 33554432, degreeTerms% "13401 1;13406 -1;22845 -1;23934 -1;29048 -2;33881 -2;33923 -1;39804 -1;31544 -1;34425 -1;39349 -2;40587 -2;44232 -1;44575 -1;38184 -1;44170 -1;39422 -2;44283 -2;40617 -1;44594 -1;45628 -1;45731 -1;46228 -2;46301 -2;46327 -1;46353 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13406 B15552.126;22845 B15552.77;23934 B15552.78;29048 B15552.79;33881 B15552.80;29048 B15552.81;33881 B15552.82;33923 B15552.83;39804 B15552.84;31544 B15552.85;34425 B15552.86;39349 B15552.87;40587 B15552.88;39349 B15552.89;40587 B15552.90;44232 B15552.91;44575 B15552.92;38184 B15552.93;44170 B15552.94;39422 B15552.95;44283 B15552.96;39422 B15552.97;44283 B15552.98;40617 B15552.99;44594 B15552.100;45628 B15552.101;45731 B15552.102;46228 B15552.103;46301 B15552.104;46228 B15552.105;46301 B15552.106;46327 B15552.107;46353 B15552.108"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13401 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-448535) 67108864, degreeTerms% "13401 1;13405 -1;22848 -1;23934 -1;29055 -2;33881 -2;33925 -1;39804 -1;31546 -1;34425 -1;39352 -2;40587 -2;44234 -1;44575 -1;38204 -1;44170 -1;39428 -2;44283 -2;40621 -1;44594 -1;45630 -1;45731 -1;46231 -2;46301 -2;46328 -1;46353 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13405 B15552.126;22848 B15552.139;23934 B15552.78;29055 B15552.111;33881 B15552.80;29055 B15552.140;33881 B15552.82;33925 B15552.113;39804 B15552.84;31546 B15552.128;34425 B15552.86;39352 B15552.115;40587 B15552.88;39352 B15552.130;40587 B15552.90;44234 B15552.117;44575 B15552.92;38204 B15552.136;44170 B15552.94;39428 B15552.119;44283 B15552.96;39428 B15552.138;44283 B15552.98;40621 B15552.121;44594 B15552.100;45630 B15552.132;45731 B15552.102;46231 B15552.123;46301 B15552.104;46231 B15552.134;46301 B15552.106;46328 B15552.125;46353 B15552.108"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13401 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-567747) 67108864, degreeTerms% "13401 1;13404 -1;22882 -1;29048 -1;29055 -1;33881 -1;23953 -1;33923 -1;33925 -1;39804 -1;38226 -1;39349 -1;39352 -1;40587 -1;44150 -1;44232 -1;44234 -1;44575 -1;31588 -1;39422 -1;39428 -1;44283 -1;34456 -1;40617 -1;40621 -1;44594 -1;45684 -1;46228 -1;46231 -1;46301 -1;45772 -1;46327 -1;46328 -1;46353 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13404 B15552.142;22882 B15552.110;29048 B15552.79;29055 B15552.111;33881 B15552.80;23953 B15552.112;33923 B15552.83;33925 B15552.113;39804 B15552.84;38226 B15552.114;39349 B15552.87;39352 B15552.115;40587 B15552.88;44150 B15552.116;44232 B15552.91;44234 B15552.117;44575 B15552.92;31588 B15552.118;39422 B15552.95;39428 B15552.119;44283 B15552.96;34456 B15552.120;40617 B15552.99;40621 B15552.121;44594 B15552.100;45684 B15552.122;46228 B15552.103;46231 B15552.123;46301 B15552.104;45772 B15552.124;46327 B15552.107;46328 B15552.125;46353 B15552.108"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-567747) 67108864, degreeTerms% "13401 1;13404 -1;22882 -1;29048 -1;29055 -1;33881 -1;23953 -1;33923 -1;33925 -1;39804 -1;38226 -1;39349 -1;39352 -1;40587 -1;44150 -1;44232 -1;44234 -1;44575 -1;31588 -1;39422 -1;39428 -1;44283 -1;34456 -1;40617 -1;40621 -1;44594 -1;45684 -1;46228 -1;46231 -1;46301 -1;45772 -1;46327 -1;46328 -1;46353 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13401 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1091535) 67108864, degreeTerms% "13401 1;13403 -1;30763 -1;31544 -1;31546 -1;34425 -1;38226 -2;39349 -2;39352 -2;40587 -2;44150 -1;44232 -1;44234 -1;44575 -1;44302 -1;45628 -1;45630 -1;45731 -1;45684 -2;46228 -2;46231 -2;46301 -2;45772 -1;46327 -1;46328 -1;46353 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13403 B15552.126;30763 B15552.127;31544 B15552.85;31546 B15552.128;34425 B15552.86;38226 B15552.114;39349 B15552.87;39352 B15552.115;40587 B15552.88;38226 B15552.129;39349 B15552.89;39352 B15552.130;40587 B15552.90;44150 B15552.116;44232 B15552.91;44234 B15552.117;44575 B15552.92;44302 B15552.143;45628 B15552.101;45630 B15552.132;45731 B15552.102;45684 B15552.122;46228 B15552.103;46231 B15552.123;46301 B15552.104;45684 B15552.133;46228 B15552.105;46231 B15552.134;46301 B15552.106;45772 B15552.124;46327 B15552.107;46328 B15552.125;46353 B15552.108"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13401 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-356397) 67108864, degreeTerms% "13401 1;13402 -1;30755 -1;38184 -1;38204 -1;44170 -1;31588 -2;39422 -2;39428 -2;44283 -2;34456 -1;40617 -1;40621 -1;44594 -1;44302 -1;45628 -1;45630 -1;45731 -1;45684 -2;46228 -2;46231 -2;46301 -2;45772 -1;46327 -1;46328 -1;46353 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13402 B15552.126;30755 B15552.135;38184 B15552.93;38204 B15552.136;44170 B15552.94;31588 B15552.118;39422 B15552.95;39428 B15552.119;44283 B15552.96;31588 B15552.137;39422 B15552.97;39428 B15552.138;44283 B15552.98;34456 B15552.120;40617 B15552.99;40621 B15552.121;44594 B15552.100;44302 B15552.143;45628 B15552.101;45630 B15552.132;45731 B15552.102;45684 B15552.122;46228 B15552.103;46231 B15552.123;46301 B15552.104;45684 B15552.133;46228 B15552.105;46231 B15552.134;46301 B15552.106;45772 B15552.124;46327 B15552.107;46328 B15552.125;46353 B15552.108"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13407 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-163737) 33554432, degreeTerms% "13407 1;13409 -1;22849 -1;23935 -1;29051 -2;33882 -3;39805 -1;31549 -1;34428 -1;39354 -4;40589 -3;44235 -3;44576 -2;38206 -1;44151 -1;45634 -1;45735 -1;46232 -2;46302 -3;46354 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13409 B15552.144;22849 B15552.77;23935 B15552.78;29051 B15552.79;33882 B15552.80;29051 B15552.81;33882 B15552.82;33882 B15552.83;39805 B15552.84;31549 B15552.85;34428 B15552.86;39354 B15552.87;40589 B15552.88;39354 B15552.89;40589 B15552.90;44235 B15552.91;44576 B15552.92;38206 B15552.93;44151 B15552.94;39354 B15552.95;44235 B15552.96;39354 B15552.97;44235 B15552.98;40589 B15552.99;44576 B15552.100;45634 B15552.101;45735 B15552.102;46232 B15552.103;46302 B15552.104;46232 B15552.105;46302 B15552.106;46302 B15552.107;46354 B15552.108"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-163737) 33554432, degreeTerms% "13407 1;13409 -1;22849 -1;23935 -1;29051 -2;33882 -3;39805 -1;31549 -1;34428 -1;39354 -4;40589 -3;44235 -3;44576 -2;38206 -1;44151 -1;45634 -1;45735 -1;46232 -2;46302 -3;46354 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13407 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-163737) 33554432, degreeTerms% "13407 1;13409 -1;22849 -1;29051 -2;33882 -3;23935 -1;39805 -1;38206 -1;39354 -4;40589 -3;44151 -1;44235 -3;44576 -2;31549 -1;34428 -1;45634 -1;46232 -2;46302 -3;45735 -1;46354 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13409 B15552.144;22849 B15552.77;23935 B15552.78;29051 B15552.79;33882 B15552.80;29051 B15552.81;33882 B15552.82;33882 B15552.83;39805 B15552.84;31549 B15552.85;34428 B15552.86;39354 B15552.87;40589 B15552.88;39354 B15552.89;40589 B15552.90;44235 B15552.91;44576 B15552.92;38206 B15552.93;44151 B15552.94;39354 B15552.95;44235 B15552.96;39354 B15552.97;44235 B15552.98;40589 B15552.99;44576 B15552.100;45634 B15552.101;45735 B15552.102;46232 B15552.103;46302 B15552.104;46232 B15552.105;46302 B15552.106;46302 B15552.107;46354 B15552.108"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-163737) 33554432, degreeTerms% "13407 1;13409 -1;22849 -1;29051 -2;33882 -3;23935 -1;39805 -1;38206 -1;39354 -4;40589 -3;44151 -1;44235 -3;44576 -2;31549 -1;34428 -1;45634 -1;46232 -2;46302 -3;45735 -1;46354 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13407 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-58499) 33554432, degreeTerms% "13407 1;13408 -1;30764 -1;31549 -2;34428 -1;38206 -2;39354 -4;40589 -2;44151 -1;44235 -2;44576 -1;44310 -1;45634 -4;45735 -2;46232 -4;46302 -4;46354 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13408 B15552.145;30764 B15552.127;31549 B15552.85;31549 B15552.128;34428 B15552.86;38206 B15552.114;39354 B15552.87;39354 B15552.115;40589 B15552.88;38206 B15552.129;39354 B15552.89;39354 B15552.130;40589 B15552.90;44151 B15552.116;44235 B15552.91;44235 B15552.117;44576 B15552.92;44310 B15552.131;45634 B15552.101;45634 B15552.132;45735 B15552.102;45634 B15552.122;46232 B15552.103;46232 B15552.123;46302 B15552.104;45634 B15552.133;46232 B15552.105;46232 B15552.134;46302 B15552.106;45735 B15552.124;46302 B15552.107;46302 B15552.125;46354 B15552.108"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13407 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-58499) 33554432, degreeTerms% "13407 1;13408 -1;30764 -1;38206 -2;44151 -1;31549 -2;39354 -4;44235 -2;34428 -1;40589 -2;44576 -1;44310 -1;45634 -4;45735 -2;46232 -4;46302 -4;46354 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13408 B15552.145;30764 B15552.127;31549 B15552.85;31549 B15552.128;34428 B15552.86;38206 B15552.114;39354 B15552.87;39354 B15552.115;40589 B15552.88;38206 B15552.129;39354 B15552.89;39354 B15552.130;40589 B15552.90;44151 B15552.116;44235 B15552.91;44235 B15552.117;44576 B15552.92;44310 B15552.131;45634 B15552.101;45634 B15552.132;45735 B15552.102;45634 B15552.122;46232 B15552.103;46232 B15552.123;46302 B15552.104;45634 B15552.133;46232 B15552.105;46232 B15552.134;46302 B15552.106;45735 B15552.124;46302 B15552.107;46302 B15552.125;46354 B15552.108"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13410 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-643363) 67108864, degreeTerms% "13410 1;13415 -1;22850 -1;23936 -1;29052 -1;33883 -1;29056 -1;33885 -1;33918 -1;39807 -1;31547 -1;34426 -1;39353 -1;40588 -1;39356 -1;40590 -1;44237 -1;44577 -1;38208 -1;44166 -1;39396 -1;44263 -1;39417 -1;44277 -1;40614 -1;44590 -1;45633 -1;45734 -1;46233 -1;46303 -1;46234 -1;46304 -1;46323 -1;46355 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13415 B15552.76;22850 B15552.77;23936 B15552.78;29052 B15552.79;33883 B15552.80;29056 B15552.81;33885 B15552.82;33918 B15552.83;39807 B15552.84;31547 B15552.85;34426 B15552.86;39353 B15552.87;40588 B15552.88;39356 B15552.89;40590 B15552.90;44237 B15552.91;44577 B15552.92;38208 B15552.93;44166 B15552.94;39396 B15552.95;44263 B15552.96;39417 B15552.97;44277 B15552.98;40614 B15552.99;44590 B15552.100;45633 B15552.101;45734 B15552.102;46233 B15552.103;46303 B15552.104;46234 B15552.105;46304 B15552.106;46323 B15552.107;46355 B15552.108"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-643363) 67108864, degreeTerms% "13410 1;13415 -1;22850 -1;23936 -1;29052 -1;33883 -1;29056 -1;33885 -1;33918 -1;39807 -1;31547 -1;34426 -1;39353 -1;40588 -1;39356 -1;40590 -1;44237 -1;44577 -1;38208 -1;44166 -1;39396 -1;44263 -1;39417 -1;44277 -1;40614 -1;44590 -1;45633 -1;45734 -1;46233 -1;46303 -1;46234 -1;46304 -1;46323 -1;46355 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13410 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-350211) 67108864, degreeTerms% "13410 1;13414 -1;22865 -1;29052 -2;33883 -1;23950 -1;33918 -2;39807 -1;38188 -1;39353 -2;40588 -1;44152 -1;44237 -2;44577 -1;31573 -1;39396 -2;44263 -1;34452 -1;40614 -2;44590 -1;45661 -1;46233 -2;46303 -1;45762 -1;46323 -2;46355 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13414 B15552.126;22865 B15552.110;29052 B15552.79;29052 B15552.111;33883 B15552.80;23950 B15552.112;33918 B15552.83;33918 B15552.113;39807 B15552.84;38188 B15552.114;39353 B15552.87;39353 B15552.115;40588 B15552.88;44152 B15552.116;44237 B15552.91;44237 B15552.117;44577 B15552.92;31573 B15552.118;39396 B15552.95;39396 B15552.119;44263 B15552.96;34452 B15552.120;40614 B15552.99;40614 B15552.121;44590 B15552.100;45661 B15552.122;46233 B15552.103;46233 B15552.123;46303 B15552.104;45762 B15552.124;46323 B15552.107;46323 B15552.125;46355 B15552.108"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13410 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-234653) 16777216, degreeTerms% "13410 1;13413 -1;22879 -1;29056 -2;33885 -1;23950 -1;33918 -2;39807 -1;38217 -1;39356 -2;40590 -1;44152 -1;44237 -2;44577 -1;31584 -1;39417 -2;44277 -1;34452 -1;40614 -2;44590 -1;45674 -1;46234 -2;46304 -1;45762 -1;46323 -2;46355 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13413 B15552.126;22879 B15552.141;29056 B15552.81;29056 B15552.140;33885 B15552.82;23950 B15552.112;33918 B15552.83;33918 B15552.113;39807 B15552.84;38217 B15552.129;39356 B15552.89;39356 B15552.130;40590 B15552.90;44152 B15552.116;44237 B15552.91;44237 B15552.117;44577 B15552.92;31584 B15552.137;39417 B15552.97;39417 B15552.138;44277 B15552.98;34452 B15552.120;40614 B15552.99;40614 B15552.121;44590 B15552.100;45674 B15552.133;46234 B15552.105;46234 B15552.134;46304 B15552.106;45762 B15552.124;46323 B15552.107;46323 B15552.125;46355 B15552.108"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows15664
end
