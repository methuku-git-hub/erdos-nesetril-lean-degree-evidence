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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941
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
public import ENReplay.Keys.P039
public import ENReplay.Keys.P056
public import ENReplay.Keys.P075
public import ENReplay.Keys.P025
public import ENReplay.Keys.P044
public import ENReplay.Keys.P049
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060

@[expose] public section

/- ENReplay.Batches.Degree.B0244 -/
section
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
end

/- ENReplay.Batches.Degree.B0245 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows15680

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13410 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-64835) 8388608, degreeTerms% "13410 1;13412 -1;30751 -1;31547 -2;34426 -1;38188 -1;39353 -2;40588 -1;38217 -1;39356 -2;40590 -1;44152 -1;44237 -2;44577 -1;44299 -1;45633 -2;45734 -1;45661 -1;46233 -2;46303 -1;45674 -1;46234 -2;46304 -1;45762 -1;46323 -2;46355 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13412 B15552.126;30751 B15552.127;31547 B15552.85;31547 B15552.128;34426 B15552.86;38188 B15552.114;39353 B15552.87;39353 B15552.115;40588 B15552.88;38217 B15552.129;39356 B15552.89;39356 B15552.130;40590 B15552.90;44152 B15552.116;44237 B15552.91;44237 B15552.117;44577 B15552.92;44299 B15552.131;45633 B15552.101;45633 B15552.132;45734 B15552.102;45661 B15552.122;46233 B15552.103;46233 B15552.123;46303 B15552.104;45674 B15552.133;46234 B15552.105;46234 B15552.134;46304 B15552.106;45762 B15552.124;46323 B15552.107;46323 B15552.125;46355 B15552.108"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13410 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-218551) 33554432, degreeTerms% "13410 1;13411 -1;30774 -1;38208 -2;44166 -1;31573 -1;39396 -2;44263 -1;31584 -1;39417 -2;44277 -1;34452 -1;40614 -2;44590 -1;44299 -1;45633 -2;45734 -1;45661 -1;46233 -2;46303 -1;45674 -1;46234 -2;46304 -1;45762 -1;46323 -2;46355 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13411 B15552.126;30774 B15552.135;38208 B15552.93;38208 B15552.136;44166 B15552.94;31573 B15552.118;39396 B15552.95;39396 B15552.119;44263 B15552.96;31584 B15552.137;39417 B15552.97;39417 B15552.138;44277 B15552.98;34452 B15552.120;40614 B15552.99;40614 B15552.121;44590 B15552.100;44299 B15552.131;45633 B15552.101;45633 B15552.132;45734 B15552.102;45661 B15552.122;46233 B15552.103;46233 B15552.123;46303 B15552.104;45674 B15552.133;46234 B15552.105;46234 B15552.134;46304 B15552.106;45762 B15552.124;46323 B15552.107;46323 B15552.125;46355 B15552.108"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13416 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-37683) 4194304, degreeTerms% "13416 1;13419 -1;22851 -1;23937 -1;29039 -1;33886 -2;29057 -1;33898 -1;39808 -1;31550 -1;34429 -1;39358 -2;40591 -2;39370 -1;40600 -1;44239 -2;44578 -2;38191 -1;44154 -1;39400 -1;44267 -1;45644 -1;45746 -1;46235 -1;46305 -2;46240 -1;46314 -1;46356 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13419 B15552.145;22851 B15552.77;23937 B15552.78;29039 B15552.79;33886 B15552.80;29057 B15552.81;33898 B15552.82;33886 B15552.83;39808 B15552.84;31550 B15552.85;34429 B15552.86;39358 B15552.87;40591 B15552.88;39370 B15552.89;40600 B15552.90;44239 B15552.91;44578 B15552.92;38191 B15552.93;44154 B15552.94;39358 B15552.95;44239 B15552.96;39400 B15552.97;44267 B15552.98;40591 B15552.99;44578 B15552.100;45644 B15552.101;45746 B15552.102;46235 B15552.103;46305 B15552.104;46240 B15552.105;46314 B15552.106;46305 B15552.107;46356 B15552.108"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13416 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-499671) 67108864, degreeTerms% "13416 1;13418 -1;22872 -1;23937 -1;29057 -1;33886 -1;29078 -1;33898 -2;39808 -1;31574 -1;34429 -1;39400 -1;40591 -1;39408 -2;40600 -2;44267 -2;44578 -2;38227 -1;44154 -1;39370 -1;44239 -1;45662 -1;45746 -1;46240 -1;46305 -1;46252 -1;46314 -2;46356 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13418 B15552.145;22872 B15552.139;23937 B15552.78;29057 B15552.146;33886 B15552.80;29078 B15552.140;33898 B15552.82;33898 B15552.113;39808 B15552.84;31574 B15552.128;34429 B15552.86;39400 B15552.115;40591 B15552.88;39408 B15552.130;40600 B15552.90;44267 B15552.117;44578 B15552.92;38227 B15552.136;44154 B15552.94;39370 B15552.119;44239 B15552.96;39408 B15552.138;44267 B15552.98;40600 B15552.121;44578 B15552.100;45662 B15552.132;45746 B15552.102;46240 B15552.147;46305 B15552.104;46252 B15552.134;46314 B15552.106;46314 B15552.125;46356 B15552.108"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13416 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-37683) 4194304, degreeTerms% "13416 1;13419 -1;22851 -1;29039 -1;29057 -1;33886 -2;23937 -1;33898 -1;39808 -1;38191 -1;39358 -2;39400 -1;40591 -2;44154 -1;44239 -2;44267 -1;44578 -2;31550 -1;39370 -1;34429 -1;40600 -1;45644 -1;46235 -1;46240 -1;46305 -2;45746 -1;46314 -1;46356 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13419 B15552.145;22851 B15552.77;23937 B15552.78;29039 B15552.79;33886 B15552.80;29057 B15552.81;33898 B15552.82;33886 B15552.83;39808 B15552.84;31550 B15552.85;34429 B15552.86;39358 B15552.87;40591 B15552.88;39370 B15552.89;40600 B15552.90;44239 B15552.91;44578 B15552.92;38191 B15552.93;44154 B15552.94;39358 B15552.95;44239 B15552.96;39400 B15552.97;44267 B15552.98;40591 B15552.99;44578 B15552.100;45644 B15552.101;45746 B15552.102;46235 B15552.103;46305 B15552.104;46240 B15552.105;46314 B15552.106;46305 B15552.107;46356 B15552.108"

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

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13416 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-499671) 67108864, degreeTerms% "13416 1;13418 -1;22872 -1;29057 -1;29078 -1;33898 -2;23937 -1;33886 -1;39808 -1;38227 -1;39370 -1;39408 -2;40600 -2;44154 -1;44239 -1;44267 -2;44578 -2;31574 -1;39400 -1;34429 -1;40591 -1;45662 -1;46240 -1;46252 -1;46314 -2;45746 -1;46305 -1;46356 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13418 B15552.145;22872 B15552.139;23937 B15552.78;29057 B15552.146;33886 B15552.80;29078 B15552.140;33898 B15552.82;33898 B15552.113;39808 B15552.84;31574 B15552.128;34429 B15552.86;39400 B15552.115;40591 B15552.88;39408 B15552.130;40600 B15552.90;44267 B15552.117;44578 B15552.92;38227 B15552.136;44154 B15552.94;39370 B15552.119;44239 B15552.96;39408 B15552.138;44267 B15552.98;40600 B15552.121;44578 B15552.100;45662 B15552.132;45746 B15552.102;46240 B15552.147;46305 B15552.104;46252 B15552.134;46314 B15552.106;46314 B15552.125;46356 B15552.108"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13416 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-661177) 67108864, degreeTerms% "13416 1;13417 -1;30765 -1;31550 -1;31574 -1;34429 -1;38191 -1;39358 -1;39400 -1;40591 -1;38227 -1;39370 -1;39408 -1;40600 -1;44154 -1;44239 -1;44267 -1;44578 -1;44311 -1;45644 -2;45662 -2;45746 -2;46235 -1;46240 -2;46305 -2;46252 -1;46314 -2;46356 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13417 B15552.145;30765 B15552.127;31550 B15552.85;31574 B15552.128;34429 B15552.86;38191 B15552.114;39358 B15552.87;39400 B15552.115;40591 B15552.88;38227 B15552.129;39370 B15552.89;39408 B15552.130;40600 B15552.90;44154 B15552.116;44239 B15552.91;44267 B15552.117;44578 B15552.92;44311 B15552.131;45644 B15552.101;45662 B15552.132;45746 B15552.102;45644 B15552.122;46235 B15552.103;46240 B15552.147;46305 B15552.104;45662 B15552.133;46240 B15552.105;46252 B15552.134;46314 B15552.106;45746 B15552.124;46305 B15552.107;46314 B15552.125;46356 B15552.108"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13416 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-661177) 67108864, degreeTerms% "13416 1;13417 -1;30765 -1;38191 -1;38227 -1;44154 -1;31550 -1;39358 -1;39370 -1;44239 -1;31574 -1;39400 -1;39408 -1;44267 -1;34429 -1;40591 -1;40600 -1;44578 -1;44311 -1;45644 -2;45662 -2;45746 -2;46235 -1;46240 -2;46305 -2;46252 -1;46314 -2;46356 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13417 B15552.145;30765 B15552.127;31550 B15552.85;31574 B15552.128;34429 B15552.86;38191 B15552.114;39358 B15552.87;39400 B15552.115;40591 B15552.88;38227 B15552.129;39370 B15552.89;39408 B15552.130;40600 B15552.90;44154 B15552.116;44239 B15552.91;44267 B15552.117;44578 B15552.92;44311 B15552.131;45644 B15552.101;45662 B15552.132;45746 B15552.102;45644 B15552.122;46235 B15552.103;46240 B15552.147;46305 B15552.104;45662 B15552.133;46240 B15552.105;46252 B15552.134;46314 B15552.106;45746 B15552.124;46305 B15552.107;46314 B15552.125;46356 B15552.108"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13420 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-442169) 33554432, degreeTerms% "13420 1;13425 -1;22852 -1;23938 -1;29041 -2;33887 -2;33890 -1;39809 -1;31551 -1;34430 -1;39359 -2;40592 -2;44240 -1;44579 -1;38192 -1;44157 -1;39362 -2;44243 -2;40594 -1;44581 -1;45645 -1;45747 -1;46236 -2;46306 -2;46308 -1;46357 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13425 B15552.126;22852 B15552.77;23938 B15552.78;29041 B15552.79;33887 B15552.80;29041 B15552.81;33887 B15552.82;33890 B15552.83;39809 B15552.84;31551 B15552.85;34430 B15552.86;39359 B15552.87;40592 B15552.88;39359 B15552.89;40592 B15552.90;44240 B15552.91;44579 B15552.92;38192 B15552.93;44157 B15552.94;39362 B15552.95;44243 B15552.96;39362 B15552.97;44243 B15552.98;40594 B15552.99;44581 B15552.100;45645 B15552.101;45747 B15552.102;46236 B15552.103;46306 B15552.104;46236 B15552.105;46306 B15552.106;46308 B15552.107;46357 B15552.108"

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

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13420 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-465599) 67108864, degreeTerms% "13420 1;13424 -1;22873 -1;23938 -1;29063 -2;33887 -2;33901 -1;39809 -1;31575 -1;34430 -1;39401 -2;40592 -2;44268 -1;44579 -1;38229 -1;44157 -1;39374 -2;44243 -2;40603 -1;44581 -1;45663 -1;45747 -1;46243 -2;46306 -2;46316 -1;46357 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13424 B15552.126;22873 B15552.139;23938 B15552.78;29063 B15552.146;33887 B15552.80;29063 B15552.148;33887 B15552.82;33901 B15552.113;39809 B15552.84;31575 B15552.128;34430 B15552.86;39401 B15552.115;40592 B15552.88;39401 B15552.130;40592 B15552.90;44268 B15552.117;44579 B15552.92;38229 B15552.136;44157 B15552.94;39374 B15552.119;44243 B15552.96;39374 B15552.138;44243 B15552.98;40603 B15552.121;44581 B15552.100;45663 B15552.132;45747 B15552.102;46243 B15552.147;46306 B15552.104;46243 B15552.149;46306 B15552.106;46316 B15552.125;46357 B15552.108"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13420 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-253409) 33554432, degreeTerms% "13420 1;13423 -1;22855 -1;29041 -1;29063 -1;33887 -1;23940 -1;33890 -1;33901 -1;39809 -1;38198 -1;39359 -1;39401 -1;40592 -1;44155 -1;44240 -1;44268 -1;44579 -1;31554 -1;39362 -1;39374 -1;44243 -1;34433 -1;40594 -1;40603 -1;44581 -1;45647 -1;46236 -1;46243 -1;46306 -1;45749 -1;46308 -1;46316 -1;46357 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13423 B15552.142;22855 B15552.110;29041 B15552.79;29063 B15552.146;33887 B15552.80;23940 B15552.112;33890 B15552.83;33901 B15552.113;39809 B15552.84;38198 B15552.114;39359 B15552.87;39401 B15552.115;40592 B15552.88;44155 B15552.116;44240 B15552.91;44268 B15552.117;44579 B15552.92;31554 B15552.118;39362 B15552.95;39374 B15552.119;44243 B15552.96;34433 B15552.120;40594 B15552.99;40603 B15552.121;44581 B15552.100;45647 B15552.122;46236 B15552.103;46243 B15552.147;46306 B15552.104;45749 B15552.124;46308 B15552.107;46316 B15552.125;46357 B15552.108"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-253409) 33554432, degreeTerms% "13420 1;13423 -1;22855 -1;29041 -1;29063 -1;33887 -1;23940 -1;33890 -1;33901 -1;39809 -1;38198 -1;39359 -1;39401 -1;40592 -1;44155 -1;44240 -1;44268 -1;44579 -1;31554 -1;39362 -1;39374 -1;44243 -1;34433 -1;40594 -1;40603 -1;44581 -1;45647 -1;46236 -1;46243 -1;46306 -1;45749 -1;46308 -1;46316 -1;46357 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13420 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-188091) 8388608, degreeTerms% "13420 1;13422 -1;30766 -1;31551 -1;31575 -1;34430 -1;38198 -2;39359 -2;39401 -2;40592 -2;44155 -1;44240 -1;44268 -1;44579 -1;44312 -1;45645 -1;45663 -1;45747 -1;45647 -2;46236 -2;46243 -2;46306 -2;45749 -1;46308 -1;46316 -1;46357 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13422 B15552.126;30766 B15552.127;31551 B15552.85;31575 B15552.128;34430 B15552.86;38198 B15552.114;39359 B15552.87;39401 B15552.115;40592 B15552.88;38198 B15552.129;39359 B15552.89;39401 B15552.130;40592 B15552.90;44155 B15552.116;44240 B15552.91;44268 B15552.117;44579 B15552.92;44312 B15552.131;45645 B15552.101;45663 B15552.132;45747 B15552.102;45647 B15552.122;46236 B15552.103;46243 B15552.147;46306 B15552.104;45647 B15552.133;46236 B15552.105;46243 B15552.149;46306 B15552.106;45749 B15552.124;46308 B15552.107;46316 B15552.125;46357 B15552.108"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13420 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-713665) 67108864, degreeTerms% "13420 1;13421 -1;30768 -1;38192 -1;38229 -1;44157 -1;31554 -2;39362 -2;39374 -2;44243 -2;34433 -1;40594 -1;40603 -1;44581 -1;44312 -1;45645 -1;45663 -1;45747 -1;45647 -2;46236 -2;46243 -2;46306 -2;45749 -1;46308 -1;46316 -1;46357 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13421 B15552.126;30768 B15552.135;38192 B15552.93;38229 B15552.136;44157 B15552.94;31554 B15552.118;39362 B15552.95;39374 B15552.119;44243 B15552.96;31554 B15552.137;39362 B15552.97;39374 B15552.138;44243 B15552.98;34433 B15552.120;40594 B15552.99;40603 B15552.121;44581 B15552.100;44312 B15552.131;45645 B15552.101;45663 B15552.132;45747 B15552.102;45647 B15552.122;46236 B15552.103;46243 B15552.147;46306 B15552.104;45647 B15552.133;46236 B15552.105;46243 B15552.149;46306 B15552.106;45749 B15552.124;46308 B15552.107;46316 B15552.125;46357 B15552.108"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13426 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-478767) 67108864, degreeTerms% "13426 1;13432 -1;22853 -1;23939 -1;29042 -1;33889 -1;29058 -1;33900 -1;33895 -1;39811 -1;31553 -1;34432 -1;39361 -1;40593 -1;39372 -1;40602 -1;44242 -1;44580 -1;38183 -1;44161 -1;39365 -1;44248 -1;39403 -1;44272 -1;40597 -1;44585 -1;45646 -1;45748 -1;46237 -1;46307 -1;46241 -1;46315 -1;46312 -1;46358 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13432 B15552.126;22853 B15552.77;23939 B15552.78;29042 B15552.79;33889 B15552.80;29058 B15552.81;33900 B15552.82;33895 B15552.83;39811 B15552.84;31553 B15552.85;34432 B15552.86;39361 B15552.87;40593 B15552.88;39372 B15552.89;40602 B15552.90;44242 B15552.91;44580 B15552.92;38183 B15552.93;44161 B15552.94;39365 B15552.95;44248 B15552.96;39403 B15552.97;44272 B15552.98;40597 B15552.99;44585 B15552.100;45646 B15552.101;45748 B15552.102;46237 B15552.103;46307 B15552.104;46241 B15552.105;46315 B15552.106;46312 B15552.107;46358 B15552.108"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13426 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-578565) 67108864, degreeTerms% "13426 1;13431 -1;22874 -1;23939 -1;29065 -1;33889 -1;29079 -1;33900 -1;33907 -1;39811 -1;31576 -1;34432 -1;39402 -1;40593 -1;39409 -1;40602 -1;44269 -1;44580 -1;38218 -1;44161 -1;39379 -1;44248 -1;39413 -1;44272 -1;40609 -1;44585 -1;45664 -1;45748 -1;46246 -1;46307 -1;46253 -1;46315 -1;46320 -1;46358 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13431 B15552.126;22874 B15552.139;23939 B15552.78;29065 B15552.146;33889 B15552.80;29079 B15552.140;33900 B15552.82;33907 B15552.113;39811 B15552.84;31576 B15552.128;34432 B15552.86;39402 B15552.115;40593 B15552.88;39409 B15552.130;40602 B15552.90;44269 B15552.117;44580 B15552.92;38218 B15552.136;44161 B15552.94;39379 B15552.119;44248 B15552.96;39413 B15552.138;44272 B15552.98;40609 B15552.121;44585 B15552.100;45664 B15552.132;45748 B15552.102;46246 B15552.147;46307 B15552.104;46253 B15552.134;46315 B15552.106;46320 B15552.125;46358 B15552.108"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15680
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15696

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13426 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-8375) 1048576, degreeTerms% "13426 1;13430 -1;22859 -1;29042 -1;29065 -1;33889 -1;23944 -1;33895 -1;33907 -1;39811 -1;38199 -1;39361 -1;39402 -1;40593 -1;44156 -1;44242 -1;44269 -1;44580 -1;31557 -1;39365 -1;39379 -1;44248 -1;34437 -1;40597 -1;40609 -1;44585 -1;45652 -1;46237 -1;46246 -1;46307 -1;45754 -1;46312 -1;46320 -1;46358 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13430 B15552.126;22859 B15552.110;29042 B15552.79;29065 B15552.146;33889 B15552.80;23944 B15552.112;33895 B15552.83;33907 B15552.113;39811 B15552.84;38199 B15552.114;39361 B15552.87;39402 B15552.115;40593 B15552.88;44156 B15552.116;44242 B15552.91;44269 B15552.117;44580 B15552.92;31557 B15552.118;39365 B15552.95;39379 B15552.119;44248 B15552.96;34437 B15552.120;40597 B15552.99;40609 B15552.121;44585 B15552.100;45652 B15552.122;46237 B15552.103;46246 B15552.147;46307 B15552.104;45754 B15552.124;46312 B15552.107;46320 B15552.125;46358 B15552.108"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13426 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-329605) 67108864, degreeTerms% "13426 1;13429 -1;22876 -1;29058 -1;29079 -1;33900 -1;23944 -1;33895 -1;33907 -1;39811 -1;38228 -1;39372 -1;39409 -1;40602 -1;44156 -1;44242 -1;44269 -1;44580 -1;31577 -1;39403 -1;39413 -1;44272 -1;34437 -1;40597 -1;40609 -1;44585 -1;45667 -1;46241 -1;46253 -1;46315 -1;45754 -1;46312 -1;46320 -1;46358 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13429 B15552.126;22876 B15552.141;29058 B15552.81;29079 B15552.140;33900 B15552.82;23944 B15552.112;33895 B15552.83;33907 B15552.113;39811 B15552.84;38228 B15552.129;39372 B15552.89;39409 B15552.130;40602 B15552.90;44156 B15552.116;44242 B15552.91;44269 B15552.117;44580 B15552.92;31577 B15552.137;39403 B15552.97;39413 B15552.138;44272 B15552.98;34437 B15552.120;40597 B15552.99;40609 B15552.121;44585 B15552.100;45667 B15552.133;46241 B15552.105;46253 B15552.134;46315 B15552.106;45754 B15552.124;46312 B15552.107;46320 B15552.125;46358 B15552.108"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13426 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-686269) 67108864, degreeTerms% "13426 1;13428 -1;30767 -1;31553 -1;31576 -1;34432 -1;38199 -1;39361 -1;39402 -1;40593 -1;38228 -1;39372 -1;39409 -1;40602 -1;44156 -1;44242 -1;44269 -1;44580 -1;44300 -1;45646 -1;45664 -1;45748 -1;45652 -1;46237 -1;46246 -1;46307 -1;45667 -1;46241 -1;46253 -1;46315 -1;45754 -1;46312 -1;46320 -1;46358 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13428 B15552.126;30767 B15552.127;31553 B15552.85;31576 B15552.128;34432 B15552.86;38199 B15552.114;39361 B15552.87;39402 B15552.115;40593 B15552.88;38228 B15552.129;39372 B15552.89;39409 B15552.130;40602 B15552.90;44156 B15552.116;44242 B15552.91;44269 B15552.117;44580 B15552.92;44300 B15552.143;45646 B15552.101;45664 B15552.132;45748 B15552.102;45652 B15552.122;46237 B15552.103;46246 B15552.147;46307 B15552.104;45667 B15552.133;46241 B15552.105;46253 B15552.134;46315 B15552.106;45754 B15552.124;46312 B15552.107;46320 B15552.125;46358 B15552.108"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13426 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-148091) 8388608, degreeTerms% "13426 1;13427 -1;30752 -1;38183 -1;38218 -1;44161 -1;31557 -1;39365 -1;39379 -1;44248 -1;31577 -1;39403 -1;39413 -1;44272 -1;34437 -1;40597 -1;40609 -1;44585 -1;44300 -1;45646 -1;45664 -1;45748 -1;45652 -1;46237 -1;46246 -1;46307 -1;45667 -1;46241 -1;46253 -1;46315 -1;45754 -1;46312 -1;46320 -1;46358 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13427 B15552.126;30752 B15552.135;38183 B15552.93;38218 B15552.136;44161 B15552.94;31557 B15552.118;39365 B15552.95;39379 B15552.119;44248 B15552.96;31577 B15552.137;39403 B15552.97;39413 B15552.138;44272 B15552.98;34437 B15552.120;40597 B15552.99;40609 B15552.121;44585 B15552.100;44300 B15552.143;45646 B15552.101;45664 B15552.132;45748 B15552.102;45652 B15552.122;46237 B15552.103;46246 B15552.147;46307 B15552.104;45667 B15552.133;46241 B15552.105;46253 B15552.134;46315 B15552.106;45754 B15552.124;46312 B15552.107;46320 B15552.125;46358 B15552.108"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13433 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-814413) 33554432, degreeTerms% "13433 1;13435 -1;22856 -1;23941 -1;29044 -1;33891 -3;29060 -1;39812 -1;31555 -1;34434 -1;39363 -2;40595 -3;39373 -2;44244 -3;44582 -2;38200 -1;44158 -1;45648 -1;45750 -1;46238 -1;46309 -3;46242 -1;46359 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13435 B15552.150;22856 B15552.77;23941 B15552.78;29044 B15552.79;33891 B15552.80;29060 B15552.81;33891 B15552.151;33891 B15552.83;39812 B15552.84;31555 B15552.85;34434 B15552.86;39363 B15552.87;40595 B15552.88;39373 B15552.89;40595 B15552.152;44244 B15552.91;44582 B15552.92;38200 B15552.93;44158 B15552.94;39363 B15552.95;44244 B15552.96;39373 B15552.97;44244 B15552.153;40595 B15552.99;44582 B15552.100;45648 B15552.101;45750 B15552.102;46238 B15552.103;46309 B15552.104;46242 B15552.105;46309 B15552.154;46309 B15552.107;46359 B15552.108"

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

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13433 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-814413) 33554432, degreeTerms% "13433 1;13435 -1;22856 -1;23941 -1;29060 -1;33891 -3;29044 -1;39812 -1;31555 -1;34434 -1;39373 -2;40595 -3;39363 -2;44244 -3;44582 -2;38200 -1;44158 -1;45648 -1;45750 -1;46242 -1;46309 -3;46238 -1;46359 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13435 B15552.150;22856 B15552.77;23941 B15552.78;29044 B15552.79;33891 B15552.80;29060 B15552.81;33891 B15552.151;33891 B15552.83;39812 B15552.84;31555 B15552.85;34434 B15552.86;39363 B15552.87;40595 B15552.88;39373 B15552.89;40595 B15552.152;44244 B15552.91;44582 B15552.92;38200 B15552.93;44158 B15552.94;39363 B15552.95;44244 B15552.96;39373 B15552.97;44244 B15552.153;40595 B15552.99;44582 B15552.100;45648 B15552.101;45750 B15552.102;46238 B15552.103;46309 B15552.104;46242 B15552.105;46309 B15552.154;46309 B15552.107;46359 B15552.108"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13433 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-814413) 33554432, degreeTerms% "13433 1;13435 -1;22856 -1;29044 -1;29060 -1;33891 -3;23941 -1;39812 -1;38200 -1;39363 -2;39373 -2;40595 -3;44158 -1;44244 -3;44582 -2;31555 -1;34434 -1;45648 -1;46238 -1;46242 -1;46309 -3;45750 -1;46359 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13435 B15552.150;22856 B15552.77;23941 B15552.78;29044 B15552.79;33891 B15552.80;29060 B15552.81;33891 B15552.151;33891 B15552.83;39812 B15552.84;31555 B15552.85;34434 B15552.86;39363 B15552.87;40595 B15552.88;39373 B15552.89;40595 B15552.152;44244 B15552.91;44582 B15552.92;38200 B15552.93;44158 B15552.94;39363 B15552.95;44244 B15552.96;39373 B15552.97;44244 B15552.153;40595 B15552.99;44582 B15552.100;45648 B15552.101;45750 B15552.102;46238 B15552.103;46309 B15552.104;46242 B15552.105;46309 B15552.154;46309 B15552.107;46359 B15552.108"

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

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13433 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-814413) 33554432, degreeTerms% "13433 1;13435 -1;22856 -1;29060 -1;29044 -1;33891 -3;23941 -1;39812 -1;38200 -1;39373 -2;39363 -2;40595 -3;44158 -1;44244 -3;44582 -2;31555 -1;34434 -1;45648 -1;46242 -1;46238 -1;46309 -3;45750 -1;46359 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13435 B15552.150;22856 B15552.77;23941 B15552.78;29044 B15552.79;33891 B15552.80;29060 B15552.81;33891 B15552.151;33891 B15552.83;39812 B15552.84;31555 B15552.85;34434 B15552.86;39363 B15552.87;40595 B15552.88;39373 B15552.89;40595 B15552.152;44244 B15552.91;44582 B15552.92;38200 B15552.93;44158 B15552.94;39363 B15552.95;44244 B15552.96;39373 B15552.97;44244 B15552.153;40595 B15552.99;44582 B15552.100;45648 B15552.101;45750 B15552.102;46238 B15552.103;46309 B15552.104;46242 B15552.105;46309 B15552.154;46309 B15552.107;46359 B15552.108"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13433 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-958449) 67108864, degreeTerms% "13433 1;13434 -1;30769 -1;31555 -2;34434 -1;38200 -2;39363 -2;39373 -2;40595 -2;44158 -1;44244 -2;44582 -1;44313 -1;45648 -4;45750 -2;46238 -2;46242 -2;46309 -4;46359 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13434 B15552.145;30769 B15552.127;31555 B15552.85;31555 B15552.155;34434 B15552.86;38200 B15552.114;39363 B15552.87;39373 B15552.115;40595 B15552.88;38200 B15552.156;39373 B15552.89;39363 B15552.130;40595 B15552.152;44158 B15552.116;44244 B15552.91;44244 B15552.157;44582 B15552.92;44313 B15552.131;45648 B15552.101;45648 B15552.158;45750 B15552.102;45648 B15552.122;46238 B15552.103;46242 B15552.123;46309 B15552.104;45648 B15552.159;46242 B15552.105;46238 B15552.134;46309 B15552.154;45750 B15552.124;46309 B15552.107;46309 B15552.160;46359 B15552.108"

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
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13433 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-958449) 67108864, degreeTerms% "13433 1;13434 -1;30769 -1;38200 -2;44158 -1;31555 -2;39363 -2;39373 -2;44244 -2;34434 -1;40595 -2;44582 -1;44313 -1;45648 -4;45750 -2;46238 -2;46242 -2;46309 -4;46359 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13434 B15552.145;30769 B15552.127;31555 B15552.85;31555 B15552.155;34434 B15552.86;38200 B15552.114;39363 B15552.87;39373 B15552.115;40595 B15552.88;38200 B15552.156;39373 B15552.89;39363 B15552.130;40595 B15552.152;44158 B15552.116;44244 B15552.91;44244 B15552.157;44582 B15552.92;44313 B15552.131;45648 B15552.101;45648 B15552.158;45750 B15552.102;45648 B15552.122;46238 B15552.103;46242 B15552.123;46309 B15552.104;45648 B15552.159;46242 B15552.105;46238 B15552.134;46309 B15552.154;45750 B15552.124;46309 B15552.107;46309 B15552.160;46359 B15552.108"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13436 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-567337) 67108864, degreeTerms% "13436 1;13442 -1;22857 -1;23942 -1;29045 -1;33893 -1;29064 -1;33903 -1;33897 -1;39814 -1;31556 -1;34436 -1;39364 -1;40596 -1;39375 -1;40605 -1;44245 -1;44583 -1;38195 -1;44162 -1;39368 -1;44250 -1;39406 -1;44274 -1;40599 -1;44587 -1;45649 -1;45751 -1;46239 -1;46310 -1;46244 -1;46317 -1;46313 -1;46360 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13442 B15552.126;22857 B15552.77;23942 B15552.78;29045 B15552.79;33893 B15552.80;29064 B15552.81;33903 B15552.82;33897 B15552.83;39814 B15552.84;31556 B15552.85;34436 B15552.86;39364 B15552.87;40596 B15552.88;39375 B15552.89;40605 B15552.90;44245 B15552.91;44583 B15552.92;38195 B15552.93;44162 B15552.94;39368 B15552.95;44250 B15552.96;39406 B15552.97;44274 B15552.98;40599 B15552.99;44587 B15552.100;45649 B15552.101;45751 B15552.102;46239 B15552.103;46310 B15552.104;46244 B15552.105;46317 B15552.106;46313 B15552.107;46360 B15552.108"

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
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13436 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1932935) 67108864, degreeTerms% "13436 1;13441 -1;22863 -1;23942 -1;29061 -1;33893 -1;29070 -1;33903 -1;33905 -1;39814 -1;31569 -1;34436 -1;39392 -1;40596 -1;39393 -1;40605 -1;44261 -1;44583 -1;38189 -1;44162 -1;39376 -1;44250 -1;39410 -1;44274 -1;40606 -1;44587 -1;45656 -1;45751 -1;46245 -1;46310 -1;46248 -1;46317 -1;46319 -1;46360 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13441 B15552.126;22863 B15552.139;23942 B15552.78;29061 B15552.146;33893 B15552.80;29070 B15552.140;33903 B15552.82;33905 B15552.113;39814 B15552.84;31569 B15552.128;34436 B15552.86;39392 B15552.115;40596 B15552.88;39393 B15552.130;40605 B15552.90;44261 B15552.117;44583 B15552.92;38189 B15552.136;44162 B15552.94;39376 B15552.119;44250 B15552.96;39410 B15552.138;44274 B15552.98;40606 B15552.121;44587 B15552.100;45656 B15552.132;45751 B15552.102;46245 B15552.147;46310 B15552.104;46248 B15552.134;46317 B15552.106;46319 B15552.125;46360 B15552.108"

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
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13436 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3975069) 67108864, degreeTerms% "13436 1;13440 -1;22860 -1;29045 -1;29061 -1;33893 -1;23945 -1;33897 -1;33905 -1;39814 -1;38201 -1;39364 -1;39392 -1;40596 -1;44159 -1;44245 -1;44261 -1;44583 -1;31558 -1;39368 -1;39376 -1;44250 -1;34438 -1;40599 -1;40606 -1;44587 -1;45653 -1;46239 -1;46245 -1;46310 -1;45755 -1;46313 -1;46319 -1;46360 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13440 B15552.126;22860 B15552.110;29045 B15552.79;29061 B15552.146;33893 B15552.80;23945 B15552.112;33897 B15552.83;33905 B15552.113;39814 B15552.84;38201 B15552.114;39364 B15552.87;39392 B15552.115;40596 B15552.88;44159 B15552.116;44245 B15552.91;44261 B15552.117;44583 B15552.92;31558 B15552.118;39368 B15552.95;39376 B15552.119;44250 B15552.96;34438 B15552.120;40599 B15552.99;40606 B15552.121;44587 B15552.100;45653 B15552.122;46239 B15552.103;46245 B15552.147;46310 B15552.104;45755 B15552.124;46313 B15552.107;46319 B15552.125;46360 B15552.108"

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
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13436 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1075153) 33554432, degreeTerms% "13436 1;13439 -1;22877 -1;29064 -1;29070 -1;33903 -1;23945 -1;33897 -1;33905 -1;39814 -1;38230 -1;39375 -1;39393 -1;40605 -1;44159 -1;44245 -1;44261 -1;44583 -1;31578 -1;39406 -1;39410 -1;44274 -1;34438 -1;40599 -1;40606 -1;44587 -1;45668 -1;46244 -1;46248 -1;46317 -1;45755 -1;46313 -1;46319 -1;46360 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13439 B15552.126;22877 B15552.141;29064 B15552.81;29070 B15552.140;33903 B15552.82;23945 B15552.112;33897 B15552.83;33905 B15552.113;39814 B15552.84;38230 B15552.129;39375 B15552.89;39393 B15552.130;40605 B15552.90;44159 B15552.116;44245 B15552.91;44261 B15552.117;44583 B15552.92;31578 B15552.137;39406 B15552.97;39410 B15552.138;44274 B15552.98;34438 B15552.120;40599 B15552.99;40606 B15552.121;44587 B15552.100;45668 B15552.133;46244 B15552.105;46248 B15552.134;46317 B15552.106;45755 B15552.124;46313 B15552.107;46319 B15552.125;46360 B15552.108"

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
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13436 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-32741) 16777216, degreeTerms% "13436 1;13438 -1;30770 -1;31556 -1;31569 -1;34436 -1;38201 -1;39364 -1;39392 -1;40596 -1;38230 -1;39375 -1;39393 -1;40605 -1;44159 -1;44245 -1;44261 -1;44583 -1;44301 -1;45649 -1;45656 -1;45751 -1;45653 -1;46239 -1;46245 -1;46310 -1;45668 -1;46244 -1;46248 -1;46317 -1;45755 -1;46313 -1;46319 -1;46360 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13438 B15552.126;30770 B15552.127;31556 B15552.85;31569 B15552.128;34436 B15552.86;38201 B15552.114;39364 B15552.87;39392 B15552.115;40596 B15552.88;38230 B15552.129;39375 B15552.89;39393 B15552.130;40605 B15552.90;44159 B15552.116;44245 B15552.91;44261 B15552.117;44583 B15552.92;44301 B15552.161;45649 B15552.101;45656 B15552.132;45751 B15552.102;45653 B15552.122;46239 B15552.103;46245 B15552.147;46310 B15552.104;45668 B15552.133;46244 B15552.105;46248 B15552.134;46317 B15552.106;45755 B15552.124;46313 B15552.107;46319 B15552.125;46360 B15552.108"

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
  DegreeReuse.fromVerified 4 ⟨6007, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13436 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-283835) 8388608, degreeTerms% "13436 1;13437 -1;30753 -1;38195 -1;38189 -1;44162 -1;31558 -1;39368 -1;39376 -1;44250 -1;31578 -1;39406 -1;39410 -1;44274 -1;34438 -1;40599 -1;40606 -1;44587 -1;44301 -1;45649 -1;45656 -1;45751 -1;45653 -1;46239 -1;46245 -1;46310 -1;45668 -1;46244 -1;46248 -1;46317 -1;45755 -1;46313 -1;46319 -1;46360 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13437 B15552.126;30753 B15552.162;38195 B15552.93;38189 B15552.136;44162 B15552.94;31558 B15552.118;39368 B15552.95;39376 B15552.119;44250 B15552.96;31578 B15552.137;39406 B15552.97;39410 B15552.138;44274 B15552.98;34438 B15552.120;40599 B15552.99;40606 B15552.121;44587 B15552.100;44301 B15552.161;45649 B15552.101;45656 B15552.132;45751 B15552.102;45653 B15552.122;46239 B15552.103;46245 B15552.147;46310 B15552.104;45668 B15552.133;46244 B15552.105;46248 B15552.134;46317 B15552.106;45755 B15552.124;46313 B15552.107;46319 B15552.125;46360 B15552.108"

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

end EN.Certificate.ReplayDegreeRows.Rows15696
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15712

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13443 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-410155) 67108864, degreeTerms% "13443 1;13448 -1;22861 -1;23946 -1;29066 -2;33916 -2;33926 -1;39821 -1;31568 -1;34448 -1;39391 -2;40611 -2;44260 -1;44588 -1;38182 -1;44172 -1;39421 -2;44290 -2;40616 -1;44596 -1;45655 -1;45757 -1;46247 -2;46321 -2;46329 -1;46361 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13448 B15552.126;22861 B15552.77;23946 B15552.78;29066 B15552.79;33916 B15552.80;29066 B15552.81;33916 B15552.82;33926 B15552.83;39821 B15552.84;31568 B15552.85;34448 B15552.86;39391 B15552.87;40611 B15552.88;39391 B15552.89;40611 B15552.90;44260 B15552.91;44588 B15552.92;38182 B15552.93;44172 B15552.94;39421 B15552.95;44290 B15552.96;39421 B15552.97;44290 B15552.98;40616 B15552.99;44596 B15552.100;45655 B15552.101;45757 B15552.102;46247 B15552.103;46321 B15552.104;46247 B15552.105;46321 B15552.106;46329 B15552.107;46361 B15552.108"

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
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13443 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-71405) 16777216, degreeTerms% "13443 1;13447 -1;22878 -1;23946 -1;29080 -2;33916 -2;33931 -1;39821 -1;31581 -1;34448 -1;39415 -2;40611 -2;44276 -1;44588 -1;38215 -1;44172 -1;39433 -2;44290 -2;40623 -1;44596 -1;45670 -1;45757 -1;46254 -2;46321 -2;46331 -1;46361 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13447 B15552.126;22878 B15552.139;23946 B15552.78;29080 B15552.111;33916 B15552.80;29080 B15552.140;33916 B15552.82;33931 B15552.113;39821 B15552.84;31581 B15552.128;34448 B15552.86;39415 B15552.115;40611 B15552.88;39415 B15552.130;40611 B15552.90;44276 B15552.117;44588 B15552.92;38215 B15552.136;44172 B15552.94;39433 B15552.119;44290 B15552.96;39433 B15552.138;44290 B15552.98;40623 B15552.121;44596 B15552.100;45670 B15552.132;45757 B15552.102;46254 B15552.123;46321 B15552.104;46254 B15552.134;46321 B15552.106;46331 B15552.125;46361 B15552.108"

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
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13443 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-252075) 67108864, degreeTerms% "13443 1;13446 -1;22883 -1;29066 -1;29080 -1;33916 -1;23954 -1;33926 -1;33931 -1;39821 -1;38231 -1;39391 -1;39415 -1;40611 -1;44164 -1;44260 -1;44276 -1;44588 -1;31585 -1;39421 -1;39433 -1;44290 -1;34453 -1;40616 -1;40623 -1;44596 -1;45682 -1;46247 -1;46254 -1;46321 -1;45770 -1;46329 -1;46331 -1;46361 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13446 B15552.142;22883 B15552.110;29066 B15552.79;29080 B15552.111;33916 B15552.80;23954 B15552.112;33926 B15552.83;33931 B15552.113;39821 B15552.84;38231 B15552.114;39391 B15552.87;39415 B15552.115;40611 B15552.88;44164 B15552.116;44260 B15552.91;44276 B15552.117;44588 B15552.92;31585 B15552.118;39421 B15552.95;39433 B15552.119;44290 B15552.96;34453 B15552.120;40616 B15552.99;40623 B15552.121;44596 B15552.100;45682 B15552.122;46247 B15552.103;46254 B15552.123;46321 B15552.104;45770 B15552.124;46329 B15552.107;46331 B15552.125;46361 B15552.108"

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

noncomputable def row3 : WeightedRow := ⟨mkRat (-252075) 67108864, degreeTerms% "13443 1;13446 -1;22883 -1;29066 -1;29080 -1;33916 -1;23954 -1;33926 -1;33931 -1;39821 -1;38231 -1;39391 -1;39415 -1;40611 -1;44164 -1;44260 -1;44276 -1;44588 -1;31585 -1;39421 -1;39433 -1;44290 -1;34453 -1;40616 -1;40623 -1;44596 -1;45682 -1;46247 -1;46254 -1;46321 -1;45770 -1;46329 -1;46331 -1;46361 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13443 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-9197) 1048576, degreeTerms% "13443 1;13445 -1;30772 -1;31568 -1;31581 -1;34448 -1;38231 -2;39391 -2;39415 -2;40611 -2;44164 -1;44260 -1;44276 -1;44588 -1;44294 -1;45655 -1;45670 -1;45757 -1;45682 -2;46247 -2;46254 -2;46321 -2;45770 -1;46329 -1;46331 -1;46361 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13445 B15552.126;30772 B15552.127;31568 B15552.85;31581 B15552.128;34448 B15552.86;38231 B15552.114;39391 B15552.87;39415 B15552.115;40611 B15552.88;38231 B15552.129;39391 B15552.89;39415 B15552.130;40611 B15552.90;44164 B15552.116;44260 B15552.91;44276 B15552.117;44588 B15552.92;44294 B15552.143;45655 B15552.101;45670 B15552.132;45757 B15552.102;45682 B15552.122;46247 B15552.103;46254 B15552.123;46321 B15552.104;45682 B15552.133;46247 B15552.105;46254 B15552.134;46321 B15552.106;45770 B15552.124;46329 B15552.107;46331 B15552.125;46361 B15552.108"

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
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13443 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-71579) 33554432, degreeTerms% "13443 1;13444 -1;30748 -1;38182 -1;38215 -1;44172 -1;31585 -2;39421 -2;39433 -2;44290 -2;34453 -1;40616 -1;40623 -1;44596 -1;44294 -1;45655 -1;45670 -1;45757 -1;45682 -2;46247 -2;46254 -2;46321 -2;45770 -1;46329 -1;46331 -1;46361 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13444 B15552.126;30748 B15552.135;38182 B15552.93;38215 B15552.136;44172 B15552.94;31585 B15552.118;39421 B15552.95;39433 B15552.119;44290 B15552.96;31585 B15552.137;39421 B15552.97;39433 B15552.138;44290 B15552.98;34453 B15552.120;40616 B15552.99;40623 B15552.121;44596 B15552.100;44294 B15552.143;45655 B15552.101;45670 B15552.132;45757 B15552.102;45682 B15552.122;46247 B15552.103;46254 B15552.123;46321 B15552.104;45682 B15552.133;46247 B15552.105;46254 B15552.134;46321 B15552.106;45770 B15552.124;46329 B15552.107;46331 B15552.125;46361 B15552.108"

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
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13449 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-847135) 33554432, degreeTerms% "13449 1;13453 -1;22864 -1;23948 -1;29071 -2;33917 -2;33928 -1;39822 -1;31570 -1;34449 -1;39394 -2;40612 -2;44262 -1;44589 -1;38186 -1;44174 -1;39424 -2;44291 -2;40618 -1;44597 -1;45657 -1;45758 -1;46249 -2;46322 -2;46330 -1;46362 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13453 B15552.76;22864 B15552.77;23948 B15552.78;29071 B15552.79;33917 B15552.80;29071 B15552.81;33917 B15552.82;33928 B15552.83;39822 B15552.84;31570 B15552.85;34449 B15552.86;39394 B15552.87;40612 B15552.88;39394 B15552.89;40612 B15552.90;44262 B15552.91;44589 B15552.92;38186 B15552.93;44174 B15552.94;39424 B15552.95;44291 B15552.96;39424 B15552.97;44291 B15552.98;40618 B15552.99;44597 B15552.100;45657 B15552.101;45758 B15552.102;46249 B15552.103;46322 B15552.104;46249 B15552.105;46322 B15552.106;46330 B15552.107;46362 B15552.108"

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

noncomputable def row7 : WeightedRow := ⟨mkRat (-847135) 33554432, degreeTerms% "13449 1;13453 -1;22864 -1;23948 -1;29071 -2;33917 -2;33928 -1;39822 -1;31570 -1;34449 -1;39394 -2;40612 -2;44262 -1;44589 -1;38186 -1;44174 -1;39424 -2;44291 -2;40618 -1;44597 -1;45657 -1;45758 -1;46249 -2;46322 -2;46330 -1;46362 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13449 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-17227) 2097152, degreeTerms% "13449 1;13452 -1;22884 -1;29071 -2;33917 -1;23955 -1;33928 -2;39822 -1;38232 -1;39394 -2;40612 -1;44165 -1;44262 -2;44589 -1;31586 -1;39424 -2;44291 -1;34454 -1;40618 -2;44597 -1;45683 -1;46249 -2;46322 -1;45771 -1;46330 -2;46362 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13452 B15552.109;22884 B15552.110;29071 B15552.79;29071 B15552.111;33917 B15552.80;23955 B15552.112;33928 B15552.83;33928 B15552.113;39822 B15552.84;38232 B15552.114;39394 B15552.87;39394 B15552.115;40612 B15552.88;44165 B15552.116;44262 B15552.91;44262 B15552.117;44589 B15552.92;31586 B15552.118;39424 B15552.95;39424 B15552.119;44291 B15552.96;34454 B15552.120;40618 B15552.99;40618 B15552.121;44597 B15552.100;45683 B15552.122;46249 B15552.103;46249 B15552.123;46322 B15552.104;45771 B15552.124;46330 B15552.107;46330 B15552.125;46362 B15552.108"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-17227) 2097152, degreeTerms% "13449 1;13452 -1;22884 -1;29071 -2;33917 -1;23955 -1;33928 -2;39822 -1;38232 -1;39394 -2;40612 -1;44165 -1;44262 -2;44589 -1;31586 -1;39424 -2;44291 -1;34454 -1;40618 -2;44597 -1;45683 -1;46249 -2;46322 -1;45771 -1;46330 -2;46362 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13449 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-710479) 16777216, degreeTerms% "13449 1;13451 -1;30773 -1;31570 -2;34449 -1;38232 -2;39394 -4;40612 -2;44165 -1;44262 -2;44589 -1;44295 -1;45657 -2;45758 -1;45683 -2;46249 -4;46322 -2;45771 -1;46330 -2;46362 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13451 B15552.126;30773 B15552.127;31570 B15552.85;31570 B15552.128;34449 B15552.86;38232 B15552.114;39394 B15552.87;39394 B15552.115;40612 B15552.88;38232 B15552.129;39394 B15552.89;39394 B15552.130;40612 B15552.90;44165 B15552.116;44262 B15552.91;44262 B15552.117;44589 B15552.92;44295 B15552.143;45657 B15552.101;45657 B15552.132;45758 B15552.102;45683 B15552.122;46249 B15552.103;46249 B15552.123;46322 B15552.104;45683 B15552.133;46249 B15552.105;46249 B15552.134;46322 B15552.106;45771 B15552.124;46330 B15552.107;46330 B15552.125;46362 B15552.108"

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
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13449 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1445089) 67108864, degreeTerms% "13449 1;13450 -1;30749 -1;38186 -2;44174 -1;31586 -2;39424 -4;44291 -2;34454 -1;40618 -2;44597 -1;44295 -1;45657 -2;45758 -1;45683 -2;46249 -4;46322 -2;45771 -1;46330 -2;46362 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13450 B15552.126;30749 B15552.135;38186 B15552.93;38186 B15552.136;44174 B15552.94;31586 B15552.118;39424 B15552.95;39424 B15552.119;44291 B15552.96;31586 B15552.137;39424 B15552.97;39424 B15552.138;44291 B15552.98;34454 B15552.120;40618 B15552.99;40618 B15552.121;44597 B15552.100;44295 B15552.143;45657 B15552.101;45657 B15552.132;45758 B15552.102;45683 B15552.122;46249 B15552.103;46249 B15552.123;46322 B15552.104;45683 B15552.133;46249 B15552.105;46249 B15552.134;46322 B15552.106;45771 B15552.124;46330 B15552.107;46330 B15552.125;46362 B15552.108"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13454 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-164965) 16777216, degreeTerms% "13454 1;13457 -1;22866 -1;23951 -1;29068 -1;33919 -2;29072 -1;33921 -1;39823 -1;31571 -1;34450 -1;39395 -2;40613 -2;39398 -1;40615 -1;44265 -2;44591 -2;38190 -1;44167 -1;39416 -1;44279 -1;45660 -1;45761 -1;46250 -1;46324 -2;46251 -1;46325 -1;46363 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13457 B15552.145;22866 B15552.77;23951 B15552.78;29068 B15552.79;33919 B15552.80;29072 B15552.81;33921 B15552.82;33919 B15552.83;39823 B15552.84;31571 B15552.85;34450 B15552.86;39395 B15552.87;40613 B15552.88;39398 B15552.89;40615 B15552.90;44265 B15552.91;44591 B15552.92;38190 B15552.93;44167 B15552.94;39395 B15552.95;44265 B15552.96;39416 B15552.97;44279 B15552.98;40613 B15552.99;44591 B15552.100;45660 B15552.101;45761 B15552.102;46250 B15552.103;46324 B15552.104;46251 B15552.105;46325 B15552.106;46324 B15552.107;46363 B15552.108"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13454 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-815699) 67108864, degreeTerms% "13454 1;13456 -1;22880 -1;23951 -1;29072 -1;33919 -1;29081 -1;33921 -2;39823 -1;31582 -1;34450 -1;39416 -1;40613 -1;39419 -2;40615 -2;44279 -2;44591 -2;38219 -1;44167 -1;39398 -1;44265 -1;45673 -1;45761 -1;46251 -1;46324 -1;46255 -1;46325 -2;46363 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13456 B15552.145;22880 B15552.139;23951 B15552.78;29072 B15552.146;33919 B15552.80;29081 B15552.140;33921 B15552.82;33921 B15552.113;39823 B15552.84;31582 B15552.128;34450 B15552.86;39416 B15552.115;40613 B15552.88;39419 B15552.130;40615 B15552.90;44279 B15552.117;44591 B15552.92;38219 B15552.136;44167 B15552.94;39398 B15552.119;44265 B15552.96;39419 B15552.138;44279 B15552.98;40615 B15552.121;44591 B15552.100;45673 B15552.132;45761 B15552.102;46251 B15552.147;46324 B15552.104;46255 B15552.134;46325 B15552.106;46325 B15552.125;46363 B15552.108"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13454 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-164965) 16777216, degreeTerms% "13454 1;13457 -1;22866 -1;29068 -1;29072 -1;33919 -2;23951 -1;33921 -1;39823 -1;38190 -1;39395 -2;39416 -1;40613 -2;44167 -1;44265 -2;44279 -1;44591 -2;31571 -1;39398 -1;34450 -1;40615 -1;45660 -1;46250 -1;46251 -1;46324 -2;45761 -1;46325 -1;46363 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13457 B15552.145;22866 B15552.77;23951 B15552.78;29068 B15552.79;33919 B15552.80;29072 B15552.81;33921 B15552.82;33919 B15552.83;39823 B15552.84;31571 B15552.85;34450 B15552.86;39395 B15552.87;40613 B15552.88;39398 B15552.89;40615 B15552.90;44265 B15552.91;44591 B15552.92;38190 B15552.93;44167 B15552.94;39395 B15552.95;44265 B15552.96;39416 B15552.97;44279 B15552.98;40613 B15552.99;44591 B15552.100;45660 B15552.101;45761 B15552.102;46250 B15552.103;46324 B15552.104;46251 B15552.105;46325 B15552.106;46324 B15552.107;46363 B15552.108"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13454 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-815699) 67108864, degreeTerms% "13454 1;13456 -1;22880 -1;29072 -1;29081 -1;33921 -2;23951 -1;33919 -1;39823 -1;38219 -1;39398 -1;39419 -2;40615 -2;44167 -1;44265 -1;44279 -2;44591 -2;31582 -1;39416 -1;34450 -1;40613 -1;45673 -1;46251 -1;46255 -1;46325 -2;45761 -1;46324 -1;46363 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13456 B15552.145;22880 B15552.139;23951 B15552.78;29072 B15552.146;33919 B15552.80;29081 B15552.140;33921 B15552.82;33921 B15552.113;39823 B15552.84;31582 B15552.128;34450 B15552.86;39416 B15552.115;40613 B15552.88;39419 B15552.130;40615 B15552.90;44279 B15552.117;44591 B15552.92;38219 B15552.136;44167 B15552.94;39398 B15552.119;44265 B15552.96;39419 B15552.138;44279 B15552.98;40615 B15552.121;44591 B15552.100;45673 B15552.132;45761 B15552.102;46251 B15552.147;46324 B15552.104;46255 B15552.134;46325 B15552.106;46325 B15552.125;46363 B15552.108"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15712
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15728

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13454 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-49597) 4194304, degreeTerms% "13454 1;13455 -1;30754 -1;31571 -1;31582 -1;34450 -1;38190 -1;39395 -1;39416 -1;40613 -1;38219 -1;39398 -1;39419 -1;40615 -1;44167 -1;44265 -1;44279 -1;44591 -1;44297 -1;45660 -2;45673 -2;45761 -2;46250 -1;46251 -2;46324 -2;46255 -1;46325 -2;46363 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13455 B15552.145;30754 B15552.127;31571 B15552.85;31582 B15552.128;34450 B15552.86;38190 B15552.114;39395 B15552.87;39416 B15552.115;40613 B15552.88;38219 B15552.129;39398 B15552.89;39419 B15552.130;40615 B15552.90;44167 B15552.116;44265 B15552.91;44279 B15552.117;44591 B15552.92;44297 B15552.131;45660 B15552.101;45673 B15552.132;45761 B15552.102;45660 B15552.122;46250 B15552.103;46251 B15552.147;46324 B15552.104;45673 B15552.133;46251 B15552.105;46255 B15552.134;46325 B15552.106;45761 B15552.124;46324 B15552.107;46325 B15552.125;46363 B15552.108"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6007, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13454 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-49597) 4194304, degreeTerms% "13454 1;13455 -1;30754 -1;38190 -1;38219 -1;44167 -1;31571 -1;39395 -1;39398 -1;44265 -1;31582 -1;39416 -1;39419 -1;44279 -1;34450 -1;40613 -1;40615 -1;44591 -1;44297 -1;45660 -2;45673 -2;45761 -2;46250 -1;46251 -2;46324 -2;46255 -1;46325 -2;46363 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13455 B15552.145;30754 B15552.127;31571 B15552.85;31582 B15552.128;34450 B15552.86;38190 B15552.114;39395 B15552.87;39416 B15552.115;40613 B15552.88;38219 B15552.129;39398 B15552.89;39419 B15552.130;40615 B15552.90;44167 B15552.116;44265 B15552.91;44279 B15552.117;44591 B15552.92;44297 B15552.131;45660 B15552.101;45673 B15552.132;45761 B15552.102;45660 B15552.122;46250 B15552.103;46251 B15552.147;46324 B15552.104;45673 B15552.133;46251 B15552.105;46255 B15552.134;46325 B15552.106;45761 B15552.124;46324 B15552.107;46325 B15552.125;46363 B15552.108"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06007.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13458 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-66559) 16777216, degreeTerms% "13458 1;13464 -1;22955 -1;23956 -1;29137 -1;33932 -1;29347 -1;34026 -1;35909 -1;40004 -1;31418 -1;34076 -1;38954 -1;40050 -1;39448 -1;40634 -1;44339 -1;44598 -1;38298 -1;44905 -1;40992 -1;45309 -1;41228 -1;45407 -1;42145 -1;46199 -1;45167 -1;45444 -1;45644 -1;46240 -1;46372 -1;46426 -1;46472 -1;46549 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13464 B15552.163;22955 B15552.164;23956 B15552.165;29137 B15552.166;33932 B15552.167;29347 B15552.168;34026 B15552.169;35909 B15552.170;40004 B15552.171;31418 B15552.172;34076 B15552.173;38954 B15552.174;40050 B15552.175;39448 B15552.176;40634 B15552.177;44339 B15552.178;44598 B15552.179;38298 B15552.180;44905 B15552.181;40992 B15552.182;45309 B15552.183;41228 B15552.184;45407 B15552.185;42145 B15552.186;46199 B15552.187;45167 B15552.188;45444 B15552.189;45644 B15552.190;46240 B15552.191;46372 B15552.192;46426 B15552.193;46472 B15552.194;46549 B15552.195"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13458 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-12405) 1048576, degreeTerms% "13458 1;13463 -1;22989 -1;23956 -1;29175 -1;33932 -1;31463 -1;34026 -1;38996 -1;40004 -1;29407 -1;34076 -1;35942 -1;40050 -1;39486 -1;40634 -1;44369 -1;44598 -1;38343 -1;44905 -1;41015 -1;45309 -1;45150 -1;45407 -1;45635 -1;46199 -1;41254 -1;45444 -1;42168 -1;46240 -1;46388 -1;46426 -1;46492 -1;46549 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13463 B15552.163;22989 B15552.196;23956 B15552.165;29175 B15552.197;33932 B15552.167;31463 B15552.198;34026 B15552.169;38996 B15552.199;40004 B15552.171;29407 B15552.200;34076 B15552.173;35942 B15552.201;40050 B15552.175;39486 B15552.202;40634 B15552.177;44369 B15552.203;44598 B15552.179;38343 B15552.204;44905 B15552.181;41015 B15552.205;45309 B15552.183;45150 B15552.206;45407 B15552.185;45635 B15552.207;46199 B15552.187;41254 B15552.208;45444 B15552.189;42168 B15552.209;46240 B15552.191;46388 B15552.210;46426 B15552.193;46492 B15552.211;46549 B15552.195"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13458 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1835283) 67108864, degreeTerms% "13458 1;13462 -1;25695 -1;29137 -1;29175 -1;33932 -1;29765 -1;35909 -1;38996 -1;40004 -1;29775 -1;38954 -1;35942 -1;40050 -1;40923 -1;44339 -1;44369 -1;44598 -1;29831 -1;40992 -1;41015 -1;45309 -1;36174 -1;42145 -1;45635 -1;46199 -1;36189 -1;45644 -1;42168 -1;46240 -1;42243 -1;46472 -1;46492 -1;46549 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13462 B15552.163;25695 B15552.212;29137 B15552.166;29175 B15552.197;33932 B15552.167;29765 B15552.213;35909 B15552.170;38996 B15552.199;40004 B15552.171;29775 B15552.214;38954 B15552.174;35942 B15552.201;40050 B15552.175;40923 B15552.215;44339 B15552.178;44369 B15552.203;44598 B15552.179;29831 B15552.216;40992 B15552.182;41015 B15552.205;45309 B15552.183;36174 B15552.217;42145 B15552.186;45635 B15552.207;46199 B15552.187;36189 B15552.218;45644 B15552.190;42168 B15552.209;46240 B15552.191;42243 B15552.219;46472 B15552.194;46492 B15552.211;46549 B15552.195"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13458 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1569037) 67108864, degreeTerms% "13458 1;13461 -1;26195 -1;29347 -1;31463 -1;34026 -1;29765 -1;35909 -1;38996 -1;40004 -1;37085 -1;39448 -1;39486 -1;40634 -1;40923 -1;44339 -1;44369 -1;44598 -1;33430 -1;41228 -1;45150 -1;45407 -1;36174 -1;42145 -1;45635 -1;46199 -1;41919 -1;46372 -1;46388 -1;46426 -1;42243 -1;46472 -1;46492 -1;46549 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13461 B15552.163;26195 B15552.220;29347 B15552.168;31463 B15552.198;34026 B15552.169;29765 B15552.213;35909 B15552.170;38996 B15552.199;40004 B15552.171;37085 B15552.221;39448 B15552.176;39486 B15552.202;40634 B15552.177;40923 B15552.215;44339 B15552.178;44369 B15552.203;44598 B15552.179;33430 B15552.222;41228 B15552.184;45150 B15552.206;45407 B15552.185;36174 B15552.217;42145 B15552.186;45635 B15552.207;46199 B15552.187;41919 B15552.223;46372 B15552.192;46388 B15552.210;46426 B15552.193;42243 B15552.219;46472 B15552.194;46492 B15552.211;46549 B15552.195"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13458 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-313905) 16777216, degreeTerms% "13458 1;13460 -1;26210 -1;31418 -1;29407 -1;34076 -1;29775 -1;38954 -1;35942 -1;40050 -1;37085 -1;39448 -1;39486 -1;40634 -1;40923 -1;44339 -1;44369 -1;44598 -1;33437 -1;45167 -1;41254 -1;45444 -1;36189 -1;45644 -1;42168 -1;46240 -1;41919 -1;46372 -1;46388 -1;46426 -1;42243 -1;46472 -1;46492 -1;46549 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13460 B15552.163;26210 B15552.224;31418 B15552.172;29407 B15552.200;34076 B15552.173;29775 B15552.214;38954 B15552.174;35942 B15552.201;40050 B15552.175;37085 B15552.221;39448 B15552.176;39486 B15552.202;40634 B15552.177;40923 B15552.215;44339 B15552.178;44369 B15552.203;44598 B15552.179;33437 B15552.225;45167 B15552.188;41254 B15552.208;45444 B15552.189;36189 B15552.218;45644 B15552.190;42168 B15552.209;46240 B15552.191;41919 B15552.223;46372 B15552.192;46388 B15552.210;46426 B15552.193;42243 B15552.219;46472 B15552.194;46492 B15552.211;46549 B15552.195"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13458 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-71011) 4194304, degreeTerms% "13458 1;13459 -1;27005 -1;38298 -1;38343 -1;44905 -1;29831 -1;40992 -1;41015 -1;45309 -1;33430 -1;41228 -1;45150 -1;45407 -1;36174 -1;42145 -1;45635 -1;46199 -1;33437 -1;45167 -1;41254 -1;45444 -1;36189 -1;45644 -1;42168 -1;46240 -1;41919 -1;46372 -1;46388 -1;46426 -1;42243 -1;46472 -1;46492 -1;46549 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13459 B15552.163;27005 B15552.226;38298 B15552.180;38343 B15552.204;44905 B15552.181;29831 B15552.216;40992 B15552.182;41015 B15552.205;45309 B15552.183;33430 B15552.222;41228 B15552.184;45150 B15552.206;45407 B15552.185;36174 B15552.217;42145 B15552.186;45635 B15552.207;46199 B15552.187;33437 B15552.225;45167 B15552.188;41254 B15552.208;45444 B15552.189;36189 B15552.218;45644 B15552.190;42168 B15552.209;46240 B15552.191;41919 B15552.223;46372 B15552.192;46388 B15552.210;46426 B15552.193;42243 B15552.219;46472 B15552.194;46492 B15552.211;46549 B15552.195"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13465 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (222957) 33554432, degreeTerms% "13465 1;13471 -1;22956 -1;23957 -1;29138 -1;33933 -1;29348 -1;34027 -1;35911 -1;40006 -1;31408 -1;34069 -1;38955 -1;40051 -1;39437 -1;40626 -1;44340 -1;44600 -1;38299 -1;44906 -1;40998 -1;45310 -1;41231 -1;45410 -1;42154 -1;46202 -1;45135 -1;45441 -1;45647 -1;46243 -1;46373 -1;46427 -1;46482 -1;46550 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13471 B15552.163;22956 B15552.164;23957 B15552.165;29138 B15552.166;33933 B15552.167;29348 B15552.168;34027 B15552.169;35911 B15552.170;40006 B15552.171;31408 B15552.172;34069 B15552.173;38955 B15552.174;40051 B15552.175;39437 B15552.176;40626 B15552.177;44340 B15552.178;44600 B15552.179;38299 B15552.180;44906 B15552.181;40998 B15552.182;45310 B15552.183;41231 B15552.184;45410 B15552.185;42154 B15552.186;46202 B15552.187;45135 B15552.227;45441 B15552.189;45647 B15552.190;46243 B15552.191;46373 B15552.228;46427 B15552.193;46482 B15552.194;46550 B15552.195"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13465 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-260009) 8388608, degreeTerms% "13465 1;13470 -1;22990 -1;23957 -1;29179 -1;33933 -1;31464 -1;34027 -1;38997 -1;40006 -1;29389 -1;34069 -1;35944 -1;40051 -1;39479 -1;40626 -1;44370 -1;44600 -1;38345 -1;44906 -1;41023 -1;45310 -1;45152 -1;45410 -1;45641 -1;46202 -1;41205 -1;45441 -1;42171 -1;46243 -1;46389 -1;46427 -1;46494 -1;46550 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13470 B15552.163;22990 B15552.196;23957 B15552.165;29179 B15552.197;33933 B15552.167;31464 B15552.198;34027 B15552.169;38997 B15552.199;40006 B15552.171;29389 B15552.200;34069 B15552.173;35944 B15552.201;40051 B15552.175;39479 B15552.202;40626 B15552.177;44370 B15552.203;44600 B15552.179;38345 B15552.204;44906 B15552.181;41023 B15552.205;45310 B15552.183;45152 B15552.206;45410 B15552.185;45641 B15552.207;46202 B15552.187;41205 B15552.208;45441 B15552.189;42171 B15552.209;46243 B15552.191;46389 B15552.229;46427 B15552.193;46494 B15552.211;46550 B15552.195"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13465 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2864849) 33554432, degreeTerms% "13465 1;13469 -1;25700 -1;29138 -1;29179 -1;33933 -1;29773 -1;35911 -1;38997 -1;40006 -1;29778 -1;38955 -1;35944 -1;40051 -1;40929 -1;44340 -1;44370 -1;44600 -1;29839 -1;40998 -1;41023 -1;45310 -1;36181 -1;42154 -1;45641 -1;46202 -1;36192 -1;45647 -1;42171 -1;46243 -1;42252 -1;46482 -1;46494 -1;46550 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13469 B15552.163;25700 B15552.212;29138 B15552.166;29179 B15552.197;33933 B15552.167;29773 B15552.213;35911 B15552.170;38997 B15552.199;40006 B15552.171;29778 B15552.214;38955 B15552.174;35944 B15552.201;40051 B15552.175;40929 B15552.215;44340 B15552.178;44370 B15552.203;44600 B15552.179;29839 B15552.216;40998 B15552.182;41023 B15552.205;45310 B15552.183;36181 B15552.217;42154 B15552.186;45641 B15552.207;46202 B15552.187;36192 B15552.218;45647 B15552.190;42171 B15552.209;46243 B15552.191;42252 B15552.219;46482 B15552.194;46494 B15552.211;46550 B15552.195"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13465 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2124633) 67108864, degreeTerms% "13465 1;13468 -1;26197 -1;29348 -1;31464 -1;34027 -1;29773 -1;35911 -1;38997 -1;40006 -1;37069 -1;39437 -1;39479 -1;40626 -1;40929 -1;44340 -1;44370 -1;44600 -1;33433 -1;41231 -1;45152 -1;45410 -1;36181 -1;42154 -1;45641 -1;46202 -1;41923 -1;46373 -1;46389 -1;46427 -1;42252 -1;46482 -1;46494 -1;46550 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13468 B15552.163;26197 B15552.220;29348 B15552.168;31464 B15552.198;34027 B15552.169;29773 B15552.213;35911 B15552.170;38997 B15552.199;40006 B15552.171;37069 B15552.230;39437 B15552.176;39479 B15552.202;40626 B15552.177;40929 B15552.215;44340 B15552.178;44370 B15552.203;44600 B15552.179;33433 B15552.222;41231 B15552.184;45152 B15552.206;45410 B15552.185;36181 B15552.217;42154 B15552.186;45641 B15552.207;46202 B15552.187;41923 B15552.223;46373 B15552.228;46389 B15552.229;46427 B15552.193;42252 B15552.219;46482 B15552.194;46494 B15552.211;46550 B15552.195"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13465 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1351567) 67108864, degreeTerms% "13465 1;13467 -1;26177 -1;31408 -1;29389 -1;34069 -1;29778 -1;38955 -1;35944 -1;40051 -1;37069 -1;39437 -1;39479 -1;40626 -1;40929 -1;44340 -1;44370 -1;44600 -1;33402 -1;45135 -1;41205 -1;45441 -1;36192 -1;45647 -1;42171 -1;46243 -1;41923 -1;46373 -1;46389 -1;46427 -1;42252 -1;46482 -1;46494 -1;46550 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13467 B15552.163;26177 B15552.224;31408 B15552.172;29389 B15552.200;34069 B15552.173;29778 B15552.214;38955 B15552.174;35944 B15552.201;40051 B15552.175;37069 B15552.230;39437 B15552.176;39479 B15552.202;40626 B15552.177;40929 B15552.215;44340 B15552.178;44370 B15552.203;44600 B15552.179;33402 B15552.225;45135 B15552.227;41205 B15552.208;45441 B15552.189;36192 B15552.218;45647 B15552.190;42171 B15552.209;46243 B15552.191;41923 B15552.223;46373 B15552.228;46389 B15552.229;46427 B15552.193;42252 B15552.219;46482 B15552.194;46494 B15552.211;46550 B15552.195"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13465 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-253779) 8388608, degreeTerms% "13465 1;13466 -1;27009 -1;38299 -1;38345 -1;44906 -1;29839 -1;40998 -1;41023 -1;45310 -1;33433 -1;41231 -1;45152 -1;45410 -1;36181 -1;42154 -1;45641 -1;46202 -1;33402 -1;45135 -1;41205 -1;45441 -1;36192 -1;45647 -1;42171 -1;46243 -1;41923 -1;46373 -1;46389 -1;46427 -1;42252 -1;46482 -1;46494 -1;46550 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13466 B15552.163;27009 B15552.226;38299 B15552.180;38345 B15552.204;44906 B15552.181;29839 B15552.216;40998 B15552.182;41023 B15552.205;45310 B15552.183;33433 B15552.222;41231 B15552.184;45152 B15552.206;45410 B15552.185;36181 B15552.217;42154 B15552.186;45641 B15552.207;46202 B15552.187;33402 B15552.225;45135 B15552.227;41205 B15552.208;45441 B15552.189;36192 B15552.218;45647 B15552.190;42171 B15552.209;46243 B15552.191;41923 B15552.223;46373 B15552.228;46389 B15552.229;46427 B15552.193;42252 B15552.219;46482 B15552.194;46494 B15552.211;46550 B15552.195"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13472 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (88303) 16777216, degreeTerms% "13472 1;13478 -1;22957 -1;23958 -1;29139 -1;33935 -1;29349 -1;34029 -1;35910 -1;40007 -1;31419 -1;34078 -1;38957 -1;40053 -1;39450 -1;40636 -1;44341 -1;44601 -1;38288 -1;44894 -1;40997 -1;45311 -1;41229 -1;45409 -1;42152 -1;46201 -1;45153 -1;45445 -1;45652 -1;46246 -1;46374 -1;46428 -1;46479 -1;46551 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13478 B15552.163;22957 B15552.164;23958 B15552.165;29139 B15552.166;33935 B15552.167;29349 B15552.168;34029 B15552.169;35910 B15552.170;40007 B15552.171;31419 B15552.172;34078 B15552.173;38957 B15552.174;40053 B15552.175;39450 B15552.176;40636 B15552.177;44341 B15552.178;44601 B15552.179;38288 B15552.180;44894 B15552.181;40997 B15552.182;45311 B15552.183;41229 B15552.184;45409 B15552.185;42152 B15552.186;46201 B15552.187;45153 B15552.227;45445 B15552.189;45652 B15552.190;46246 B15552.191;46374 B15552.228;46428 B15552.193;46479 B15552.194;46551 B15552.195"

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
  DegreeReuse.fromVerified 4 ⟨6010, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13472 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1251879) 67108864, degreeTerms% "13472 1;13477 -1;22991 -1;23958 -1;29180 -1;33935 -1;31465 -1;34029 -1;38998 -1;40007 -1;29408 -1;34078 -1;35946 -1;40053 -1;39487 -1;40636 -1;44371 -1;44601 -1;38328 -1;44894 -1;41021 -1;45311 -1;45151 -1;45409 -1;45640 -1;46201 -1;41256 -1;45445 -1;42177 -1;46246 -1;46392 -1;46428 -1;46497 -1;46551 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13477 B15552.163;22991 B15552.196;23958 B15552.165;29180 B15552.197;33935 B15552.167;31465 B15552.198;34029 B15552.169;38998 B15552.199;40007 B15552.171;29408 B15552.200;34078 B15552.173;35946 B15552.201;40053 B15552.175;39487 B15552.202;40636 B15552.177;44371 B15552.203;44601 B15552.179;38328 B15552.204;44894 B15552.181;41021 B15552.205;45311 B15552.183;45151 B15552.206;45409 B15552.185;45640 B15552.207;46201 B15552.187;41256 B15552.208;45445 B15552.189;42177 B15552.209;46246 B15552.191;46392 B15552.210;46428 B15552.193;46497 B15552.211;46551 B15552.195"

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

end EN.Certificate.ReplayDegreeRows.Rows15728
end
end
