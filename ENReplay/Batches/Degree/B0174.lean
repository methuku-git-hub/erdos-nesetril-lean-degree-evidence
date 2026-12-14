module

meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayCompact.Counts6Part019
public import EN.Certificate.ReplayDegreeMaskMoves.Rows11136
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import ENReplay.Keys.P031
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P036
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P043
public import ENReplay.Keys.P045
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P053
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import ENReplay.Keys.P046
public import ENReplay.Keys.P048
public import ENReplay.Keys.P052

@[expose] public section

/- ENReplay.Batches.Degree.B0174 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows11136

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09167 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-17823363) 67108864, degreeTerms% "09167 1;09169 -1;21955 -1;22954 -1;26641 -2;27107 -2;31014 -1;31182 -1;25319 -1;30475 -1;35140 -2;36893 -2;38025 -1;38063 -1;32364 -1;38493 -1;39185 -2;39263 -2;39942 -1;40003 -1;35456 -1;40363 -1;40407 -2;40462 -2;40502 -1;40548 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09169 B11136.0;21955 B11136.1;22954 B11136.2;26641 B11136.3;27107 B11136.4;26641 B11136.5;27107 B11136.6;31014 B11136.7;31182 B11136.8;25319 B11136.9;30475 B11136.10;35140 B11136.11;36893 B11136.12;35140 B11136.13;36893 B11136.14;38025 B11136.15;38063 B11136.16;32364 B11136.17;38493 B11136.18;39185 B11136.19;39263 B11136.20;39185 B11136.21;39263 B11136.22;39942 B11136.23;40003 B11136.24;35456 B11136.25;40363 B11136.26;40407 B11136.27;40462 B11136.28;40407 B11136.29;40462 B11136.30;40502 B11136.31;40548 B11136.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09167 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3938679) 67108864, degreeTerms% "09167 1;09168 -1;30407 -1;34795 -1;34945 -2;35285 -2;35905 -1;36029 -1;32332 -1;38490 -1;39181 -2;39259 -2;39939 -1;40000 -1;32364 -1;38493 -1;39185 -2;39263 -2;39942 -1;40003 -1;35456 -1;40363 -1;40407 -2;40462 -2;40502 -1;40548 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09168 B11136.0;30407 B11136.33;34795 B11136.34;34945 B11136.35;35285 B11136.36;34945 B11136.37;35285 B11136.38;35905 B11136.39;36029 B11136.40;32332 B11136.41;38490 B11136.42;39181 B11136.43;39259 B11136.44;39181 B11136.45;39259 B11136.46;39939 B11136.47;40000 B11136.48;32364 B11136.17;38493 B11136.18;39185 B11136.19;39263 B11136.20;39185 B11136.21;39263 B11136.22;39942 B11136.23;40003 B11136.24;35456 B11136.25;40363 B11136.26;40407 B11136.27;40462 B11136.28;40407 B11136.29;40462 B11136.30;40502 B11136.31;40548 B11136.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03164 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2107067) 33554432, degreeTerms% "03164 1;03165 -1;09177 -1;11168 -2;11807 -1;12920 -2;14716 -2;14749 -2;15478 -2;14518 -1;15171 -2;15659 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03165 B11136.49;09177 B11136.50;12920 B11136.51;12920 B11136.52;14518 B11136.53;11168 B11136.54;14716 B11136.55;14749 B11136.56;15171 B11136.57;11168 B11136.58;14749 B11136.59;14716 B11136.60;15171 B11136.61;11807 B11136.62;15478 B11136.63;15478 B11136.64;15659 B11136.65"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03164 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-3359677) 67108864, degreeTerms% "03164 1;03167 -1;08380 -1;11168 -1;11024 -1;11807 -1;10462 -1;14716 -1;13861 -2;15478 -2;10497 -1;14749 -1;11506 -1;15171 -1;14351 -1;15659 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03167 B11136.66;08380 B11136.67;10462 B11136.68;10497 B11136.69;11506 B11136.70;11024 B11136.71;13861 B11136.72;13861 B11136.73;14351 B11136.74;11168 B11136.54;14716 B11136.55;14749 B11136.56;15171 B11136.57;11807 B11136.62;15478 B11136.63;15478 B11136.64;15659 B11136.65"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03164 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3359677) 67108864, degreeTerms% "03164 1;03167 -1;08380 -1;11168 -1;11024 -1;11807 -1;10497 -1;14749 -1;13861 -2;15478 -2;10462 -1;14716 -1;11506 -1;15171 -1;14351 -1;15659 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03167 B11136.66;08380 B11136.67;10462 B11136.68;10497 B11136.69;11506 B11136.70;11024 B11136.71;13861 B11136.72;13861 B11136.73;14351 B11136.74;11168 B11136.54;14716 B11136.55;14749 B11136.56;15171 B11136.57;11807 B11136.62;15478 B11136.63;15478 B11136.64;15659 B11136.65"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03164 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-94553) 8388608, degreeTerms% "03164 1;03171 -1;06691 -1;12920 -1;10462 -1;14716 -1;10497 -1;14749 -1;13861 -1;15478 -1;08091 -1;14518 -1;11506 -2;15171 -2;14351 -1;15659 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03171 B11136.66;06691 B11136.75;08091 B11136.76;10462 B11136.68;11506 B11136.70;10497 B11136.77;11506 B11136.78;13861 B11136.72;14351 B11136.74;12920 B11136.51;14518 B11136.53;14716 B11136.55;15171 B11136.57;14749 B11136.59;15171 B11136.61;15478 B11136.63;15659 B11136.65"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03164 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-94553) 8388608, degreeTerms% "03164 1;03171 -1;06691 -1;12920 -1;10497 -1;14749 -1;10462 -1;14716 -1;13861 -1;15478 -1;08091 -1;14518 -1;11506 -2;15171 -2;14351 -1;15659 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03171 B11136.66;06691 B11136.75;08091 B11136.76;10462 B11136.68;11506 B11136.70;10497 B11136.77;11506 B11136.78;13861 B11136.72;14351 B11136.74;12920 B11136.51;14518 B11136.53;14716 B11136.55;15171 B11136.57;14749 B11136.59;15171 B11136.61;15478 B11136.63;15659 B11136.65"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09173 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2211499) 33554432, degreeTerms% "09173 1;09177 -1;17866 -1;19755 -2;21040 -1;22947 -2;27096 -2;27105 -2;31179 -2;30478 -1;36895 -2;38064 -1;34796 -1;35286 -2;36030 -1;38491 -2;39260 -2;39262 -2;40001 -2;40364 -1;40463 -2;40549 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09177 B11136.0;17866 B11136.79;19755 B11136.80;19755 B11136.81;21040 B11136.82;22947 B11136.83;27096 B11136.84;27105 B11136.85;31179 B11136.86;22947 B11136.87;27105 B11136.4;27096 B11136.6;31179 B11136.88;30478 B11136.10;36895 B11136.12;36895 B11136.89;38064 B11136.16;34796 B11136.34;35286 B11136.36;35286 B11136.90;36030 B11136.40;38491 B11136.42;39260 B11136.44;39262 B11136.46;40001 B11136.48;38491 B11136.91;39262 B11136.20;39260 B11136.22;40001 B11136.92;40364 B11136.26;40463 B11136.28;40463 B11136.93;40549 B11136.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09173 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-876263) 16777216, degreeTerms% "09173 1;09176 -1;18872 -1;19755 -1;20949 -1;21040 -1;26630 -1;27096 -1;31006 -2;31179 -2;26639 -1;27105 -1;35143 -1;36895 -1;38026 -1;38064 -1;34946 -1;35286 -1;35906 -1;36030 -1;39182 -1;39260 -1;39940 -2;40001 -2;39184 -1;39262 -1;40408 -1;40463 -1;40503 -1;40549 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09176 B11136.94;18872 B11136.95;19755 B11136.80;20949 B11136.96;21040 B11136.82;26630 B11136.97;27096 B11136.84;31006 B11136.98;31179 B11136.86;26639 B11136.3;27105 B11136.4;31006 B11136.99;31179 B11136.88;35143 B11136.11;36895 B11136.12;38026 B11136.15;38064 B11136.16;34946 B11136.35;35286 B11136.36;35906 B11136.39;36030 B11136.40;39182 B11136.43;39260 B11136.44;39940 B11136.47;40001 B11136.48;39184 B11136.19;39262 B11136.20;39940 B11136.100;40001 B11136.92;40408 B11136.27;40463 B11136.28;40503 B11136.31;40549 B11136.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09173 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-876263) 16777216, degreeTerms% "09173 1;09176 -1;18872 -1;19755 -1;20949 -1;21040 -1;26639 -1;27105 -1;31006 -2;31179 -2;26630 -1;27096 -1;35143 -1;36895 -1;38026 -1;38064 -1;34946 -1;35286 -1;35906 -1;36030 -1;39184 -1;39262 -1;39940 -2;40001 -2;39182 -1;39260 -1;40408 -1;40463 -1;40503 -1;40549 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09176 B11136.94;18872 B11136.95;19755 B11136.80;20949 B11136.96;21040 B11136.82;26630 B11136.97;27096 B11136.84;31006 B11136.98;31179 B11136.86;26639 B11136.3;27105 B11136.4;31006 B11136.99;31179 B11136.88;35143 B11136.11;36895 B11136.12;38026 B11136.15;38064 B11136.16;34946 B11136.35;35286 B11136.36;35906 B11136.39;36030 B11136.40;39182 B11136.43;39260 B11136.44;39940 B11136.47;40001 B11136.48;39184 B11136.19;39262 B11136.20;39940 B11136.100;40001 B11136.92;40408 B11136.27;40463 B11136.28;40503 B11136.31;40549 B11136.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09173 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2147695) 16777216, degreeTerms% "09173 1;09175 -1;21940 -1;22947 -1;26630 -1;27096 -1;26639 -1;27105 -1;31006 -1;31179 -1;25322 -1;30478 -1;35143 -2;36895 -2;38026 -1;38064 -1;32338 -1;38491 -1;39182 -1;39260 -1;39184 -1;39262 -1;39940 -1;40001 -1;35459 -1;40364 -1;40408 -2;40463 -2;40503 -1;40549 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09175 B11136.94;21940 B11136.101;22947 B11136.83;26630 B11136.97;27096 B11136.84;26639 B11136.102;27105 B11136.85;31006 B11136.98;31179 B11136.86;25322 B11136.9;30478 B11136.10;35143 B11136.11;36895 B11136.12;35143 B11136.103;36895 B11136.89;38026 B11136.15;38064 B11136.16;32338 B11136.41;38491 B11136.42;39182 B11136.43;39260 B11136.44;39184 B11136.45;39262 B11136.46;39940 B11136.47;40001 B11136.48;35459 B11136.25;40364 B11136.26;40408 B11136.27;40463 B11136.28;40408 B11136.104;40463 B11136.93;40503 B11136.31;40549 B11136.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09173 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2147695) 16777216, degreeTerms% "09173 1;09175 -1;21940 -1;22947 -1;26639 -1;27105 -1;26630 -1;27096 -1;31006 -1;31179 -1;25322 -1;30478 -1;35143 -2;36895 -2;38026 -1;38064 -1;32338 -1;38491 -1;39184 -1;39262 -1;39182 -1;39260 -1;39940 -1;40001 -1;35459 -1;40364 -1;40408 -2;40463 -2;40503 -1;40549 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09175 B11136.94;21940 B11136.101;22947 B11136.83;26630 B11136.97;27096 B11136.84;26639 B11136.102;27105 B11136.85;31006 B11136.98;31179 B11136.86;25322 B11136.9;30478 B11136.10;35143 B11136.11;36895 B11136.12;35143 B11136.103;36895 B11136.89;38026 B11136.15;38064 B11136.16;32338 B11136.41;38491 B11136.42;39182 B11136.43;39260 B11136.44;39184 B11136.45;39262 B11136.46;39940 B11136.47;40001 B11136.48;35459 B11136.25;40364 B11136.26;40408 B11136.27;40463 B11136.28;40408 B11136.104;40463 B11136.93;40503 B11136.31;40549 B11136.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1788, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09173 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-956979) 4194304, degreeTerms% "09173 1;09174 -1;30410 -1;34796 -1;34946 -2;35286 -2;35906 -1;36030 -1;32338 -2;38491 -2;39182 -2;39260 -2;39184 -2;39262 -2;39940 -2;40001 -2;35459 -1;40364 -1;40408 -2;40463 -2;40503 -1;40549 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09174 B11136.0;30410 B11136.33;34796 B11136.34;34946 B11136.35;35286 B11136.36;34946 B11136.105;35286 B11136.90;35906 B11136.39;36030 B11136.40;32338 B11136.41;38491 B11136.42;39182 B11136.43;39260 B11136.44;39184 B11136.45;39262 B11136.46;39940 B11136.47;40001 B11136.48;32338 B11136.106;38491 B11136.91;39184 B11136.19;39262 B11136.20;39182 B11136.21;39260 B11136.22;39940 B11136.100;40001 B11136.92;35459 B11136.25;40364 B11136.26;40408 B11136.27;40463 B11136.28;40408 B11136.104;40463 B11136.93;40503 B11136.31;40549 B11136.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01788.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03527 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-625161) 67108864, degreeTerms% "03527 1;03530 -1;09183 -1;11260 -1;11486 -1;11835 -1;13667 -2;14885 -2;15132 -2;15513 -2;15242 -1;15568 -1;15801 -1;15835 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03530 B11136.107;09183 B11136.108;11260 B11136.109;11486 B11136.110;11835 B11136.111;13667 B11136.112;14885 B11136.113;15132 B11136.114;15513 B11136.115;13667 B11136.116;14885 B11136.117;15132 B11136.118;15513 B11136.119;15242 B11136.120;15568 B11136.121;15801 B11136.122;15835 B11136.123"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03527 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-73081) 8388608, degreeTerms% "03527 1;03534 -1;08482 -1;11260 -1;11304 -1;11835 -1;11343 -2;14885 -2;14958 -2;15513 -2;11861 -1;15568 -1;15610 -1;15835 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03534 B11136.107;08482 B11136.124;11260 B11136.109;11304 B11136.125;11835 B11136.111;11343 B11136.126;14885 B11136.113;14958 B11136.127;15513 B11136.115;11343 B11136.128;14885 B11136.117;14958 B11136.129;15513 B11136.119;11861 B11136.130;15568 B11136.121;15610 B11136.131;15835 B11136.123"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03527 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-499791) 33554432, degreeTerms% "03527 1;03529 -1;09301 -1;11486 -1;11304 -1;11835 -1;13805 -2;15132 -2;14958 -2;15513 -2;15251 -1;15801 -1;15610 -1;15835 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03529 B11136.107;09301 B11136.132;11304 B11136.125;11486 B11136.110;11835 B11136.111;13805 B11136.133;14958 B11136.127;15132 B11136.114;15513 B11136.115;13805 B11136.134;14958 B11136.129;15132 B11136.118;15513 B11136.119;15251 B11136.135;15610 B11136.131;15801 B11136.122;15835 B11136.123"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows11136
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11152

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03527 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-454853) 67108864, degreeTerms% "03527 1;03528 -1;09321 -1;13667 -1;11343 -1;14885 -1;13805 -1;15132 -1;14958 -1;15513 -1;11598 -1;15242 -1;11861 -1;15568 -1;15251 -1;15801 -1;15610 -1;15835 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03528 B11136.136;09321 B11136.137;11343 B11136.126;13667 B11136.112;14885 B11136.113;13805 B11136.133;14958 B11136.127;15132 B11136.114;15513 B11136.115;11598 B11136.138;11861 B11136.130;15242 B11136.120;15568 B11136.121;15251 B11136.135;15610 B11136.131;15801 B11136.122;15835 B11136.123"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-454853) 67108864, degreeTerms% "03527 1;03528 -1;09321 -1;13667 -1;11343 -1;14885 -1;13805 -1;15132 -1;14958 -1;15513 -1;11598 -1;15242 -1;11861 -1;15568 -1;15251 -1;15801 -1;15610 -1;15835 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09178 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-585887) 67108864, degreeTerms% "09178 1;09183 -1;17867 -1;19760 -1;19802 -1;21041 -1;23021 -2;27118 -2;27196 -2;31185 -2;30597 -1;36909 -1;36964 -1;38065 -1;34799 -1;35292 -1;35343 -1;36033 -1;38544 -2;39358 -2;39527 -2;40109 -2;40420 -1;40591 -1;40662 -1;40807 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09183 B11136.139;17867 B11136.140;19760 B11136.141;19802 B11136.142;21041 B11136.143;23021 B11136.144;27118 B11136.145;27196 B11136.146;31185 B11136.147;23021 B11136.148;27118 B11136.149;27196 B11136.150;31185 B11136.151;30597 B11136.152;36909 B11136.153;36964 B11136.154;38065 B11136.155;34799 B11136.156;35292 B11136.157;35343 B11136.158;36033 B11136.159;38544 B11136.160;39358 B11136.161;39527 B11136.162;40109 B11136.163;38544 B11136.164;39358 B11136.165;39527 B11136.166;40109 B11136.167;40420 B11136.168;40591 B11136.169;40662 B11136.170;40807 B11136.171"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09178 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (1175111) 67108864, degreeTerms% "09178 1;09182 -1;18886 -1;19760 -1;20953 -1;21041 -1;26652 -2;27118 -2;31017 -2;31185 -2;35649 -1;36909 -1;38027 -1;38065 -1;34961 -1;35292 -1;35909 -1;36033 -1;39267 -2;39358 -2;40004 -2;40109 -2;40550 -1;40591 -1;40731 -1;40807 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09182 B11136.139;18886 B11136.172;19760 B11136.141;20953 B11136.173;21041 B11136.143;26652 B11136.174;27118 B11136.145;31017 B11136.175;31185 B11136.147;26652 B11136.176;27118 B11136.149;31017 B11136.177;31185 B11136.151;35649 B11136.178;36909 B11136.153;38027 B11136.179;38065 B11136.155;34961 B11136.180;35292 B11136.157;35909 B11136.181;36033 B11136.159;39267 B11136.182;39358 B11136.161;40004 B11136.183;40109 B11136.163;39267 B11136.184;39358 B11136.165;40004 B11136.185;40109 B11136.167;40550 B11136.186;40591 B11136.169;40731 B11136.187;40807 B11136.171"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09178 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (23385) 33554432, degreeTerms% "09178 1;09181 -1;19335 -1;19802 -1;20953 -1;21041 -1;26850 -2;27196 -2;31017 -2;31185 -2;36875 -1;36964 -1;38027 -1;38065 -1;35194 -1;35343 -1;35909 -1;36033 -1;39436 -2;39527 -2;40004 -2;40109 -2;40625 -1;40662 -1;40731 -1;40807 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09181 B11136.139;19335 B11136.188;19802 B11136.142;20953 B11136.173;21041 B11136.143;26850 B11136.189;27196 B11136.146;31017 B11136.175;31185 B11136.147;26850 B11136.190;27196 B11136.150;31017 B11136.177;31185 B11136.151;36875 B11136.191;36964 B11136.154;38027 B11136.179;38065 B11136.155;35194 B11136.192;35343 B11136.158;35909 B11136.181;36033 B11136.159;39436 B11136.193;39527 B11136.162;40004 B11136.183;40109 B11136.163;39436 B11136.194;39527 B11136.166;40004 B11136.185;40109 B11136.167;40625 B11136.195;40662 B11136.170;40731 B11136.187;40807 B11136.171"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09178 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (563305) 67108864, degreeTerms% "09178 1;09180 -1;22553 -1;23021 -1;26652 -1;27118 -1;26850 -1;27196 -1;31017 -1;31185 -1;28951 -1;30597 -1;35649 -1;36909 -1;36875 -1;36964 -1;38027 -1;38065 -1;38494 -1;38544 -1;39267 -1;39358 -1;39436 -1;39527 -1;40004 -1;40109 -1;40365 -1;40420 -1;40550 -1;40591 -1;40625 -1;40662 -1;40731 -1;40807 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09180 B11136.196;22553 B11136.197;23021 B11136.144;26652 B11136.174;27118 B11136.145;26850 B11136.189;27196 B11136.146;31017 B11136.175;31185 B11136.147;28951 B11136.198;30597 B11136.152;35649 B11136.178;36909 B11136.153;36875 B11136.191;36964 B11136.154;38027 B11136.179;38065 B11136.155;38494 B11136.199;38544 B11136.160;39267 B11136.182;39358 B11136.161;39436 B11136.193;39527 B11136.162;40004 B11136.183;40109 B11136.163;40365 B11136.200;40420 B11136.168;40550 B11136.186;40591 B11136.169;40625 B11136.195;40662 B11136.170;40731 B11136.187;40807 B11136.171"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (563305) 67108864, degreeTerms% "09178 1;09180 -1;22553 -1;23021 -1;26652 -1;27118 -1;26850 -1;27196 -1;31017 -1;31185 -1;28951 -1;30597 -1;35649 -1;36909 -1;36875 -1;36964 -1;38027 -1;38065 -1;38494 -1;38544 -1;39267 -1;39358 -1;39436 -1;39527 -1;40004 -1;40109 -1;40365 -1;40420 -1;40550 -1;40591 -1;40625 -1;40662 -1;40731 -1;40807 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09178 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-64821) 8388608, degreeTerms% "09178 1;09179 -1;34716 -1;34799 -1;34961 -1;35292 -1;35194 -1;35343 -1;35909 -1;36033 -1;38494 -2;38544 -2;39267 -2;39358 -2;39436 -2;39527 -2;40004 -2;40109 -2;40365 -1;40420 -1;40550 -1;40591 -1;40625 -1;40662 -1;40731 -1;40807 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09179 B11136.139;34716 B11136.201;34799 B11136.156;34961 B11136.180;35292 B11136.157;35194 B11136.192;35343 B11136.158;35909 B11136.181;36033 B11136.159;38494 B11136.199;38544 B11136.160;39267 B11136.182;39358 B11136.161;39436 B11136.193;39527 B11136.162;40004 B11136.183;40109 B11136.163;38494 B11136.202;38544 B11136.164;39267 B11136.184;39358 B11136.165;39436 B11136.194;39527 B11136.166;40004 B11136.185;40109 B11136.167;40365 B11136.200;40420 B11136.168;40550 B11136.186;40591 B11136.169;40625 B11136.195;40662 B11136.170;40731 B11136.187;40807 B11136.171"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03571 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1533653) 67108864, degreeTerms% "03571 1;03575 -1;09190 -1;11286 -1;11493 -1;11851 -1;13634 -1;14918 -1;15137 -1;15538 -1;13674 -1;14925 -1;15151 -1;15544 -1;15180 -1;15585 -1;15811 -1;15865 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03575 B11136.107;09190 B11136.108;11286 B11136.109;11493 B11136.110;11851 B11136.111;13634 B11136.112;14918 B11136.113;15137 B11136.114;15538 B11136.115;13674 B11136.116;14925 B11136.117;15151 B11136.118;15544 B11136.119;15180 B11136.203;15585 B11136.121;15811 B11136.204;15865 B11136.123"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03571 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1030873) 67108864, degreeTerms% "03571 1;03580 -1;08505 -1;11286 -1;11337 -1;11851 -1;11363 -1;14918 -1;14998 -1;15538 -1;11384 -1;14925 -1;15012 -1;15544 -1;11871 -1;15585 -1;15622 -1;15865 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03580 B11136.107;08505 B11136.124;11286 B11136.109;11337 B11136.125;11851 B11136.111;11363 B11136.126;14918 B11136.113;14998 B11136.127;15538 B11136.115;11384 B11136.128;14925 B11136.117;15012 B11136.129;15544 B11136.119;11871 B11136.130;15585 B11136.121;15622 B11136.131;15865 B11136.123"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03571 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-23341) 4194304, degreeTerms% "03571 1;03574 -1;09315 -1;11493 -1;11337 -1;11851 -1;13757 -1;15137 -1;14998 -1;15538 -1;13817 -1;15151 -1;15012 -1;15544 -1;15235 -1;15811 -1;15622 -1;15865 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03574 B11136.107;09315 B11136.132;11337 B11136.125;11493 B11136.110;11851 B11136.111;13757 B11136.205;14998 B11136.127;15137 B11136.114;15538 B11136.115;13817 B11136.134;15012 B11136.129;15151 B11136.118;15544 B11136.119;15235 B11136.206;15622 B11136.131;15811 B11136.204;15865 B11136.123"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03571 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-85863) 33554432, degreeTerms% "03571 1;03573 -1;09247 -1;13634 -1;11363 -1;14918 -1;13757 -1;15137 -1;14998 -1;15538 -1;11566 -1;15180 -1;11871 -1;15585 -1;15235 -1;15811 -1;15622 -1;15865 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03573 B11136.107;09247 B11136.137;11363 B11136.126;13634 B11136.112;14918 B11136.113;13757 B11136.205;14998 B11136.127;15137 B11136.114;15538 B11136.115;11566 B11136.138;11871 B11136.130;15180 B11136.203;15585 B11136.121;15235 B11136.206;15622 B11136.131;15811 B11136.204;15865 B11136.123"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03571 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-466203) 16777216, degreeTerms% "03571 1;03572 -1;09334 -1;13674 -1;11384 -1;14925 -1;13817 -1;15151 -1;15012 -1;15544 -1;11566 -1;15180 -1;11871 -1;15585 -1;15235 -1;15811 -1;15622 -1;15865 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03572 B11136.107;09334 B11136.207;11384 B11136.128;13674 B11136.116;14925 B11136.117;13817 B11136.134;15012 B11136.129;15151 B11136.118;15544 B11136.119;11566 B11136.138;11871 B11136.130;15180 B11136.203;15585 B11136.121;15235 B11136.206;15622 B11136.131;15811 B11136.204;15865 B11136.123"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09184 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-385051) 16777216, degreeTerms% "09184 1;09190 -1;17868 -1;19761 -1;19803 -1;21042 -1;23011 -1;27119 -1;27197 -1;31186 -1;23022 -1;27120 -1;27199 -1;31187 -1;30587 -1;36910 -1;36966 -1;38067 -1;34801 -1;35295 -1;35346 -1;36036 -1;38545 -1;39359 -1;39528 -1;40110 -1;38546 -1;39360 -1;39529 -1;40111 -1;40421 -1;40592 -1;40663 -1;40808 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09190 B11136.139;17868 B11136.140;19761 B11136.141;19803 B11136.142;21042 B11136.143;23011 B11136.144;27119 B11136.145;27197 B11136.146;31186 B11136.147;23022 B11136.148;27120 B11136.149;27199 B11136.150;31187 B11136.151;30587 B11136.152;36910 B11136.153;36966 B11136.208;38067 B11136.155;34801 B11136.156;35295 B11136.157;35346 B11136.158;36036 B11136.159;38545 B11136.160;39359 B11136.161;39528 B11136.162;40110 B11136.163;38546 B11136.164;39360 B11136.165;39529 B11136.166;40111 B11136.167;40421 B11136.168;40592 B11136.169;40663 B11136.170;40808 B11136.171"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09184 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-556537) 67108864, degreeTerms% "09184 1;09189 -1;18890 -1;19761 -1;20954 -1;21042 -1;26653 -1;27119 -1;31018 -1;31186 -1;26654 -1;27120 -1;31019 -1;31187 -1;35651 -1;36910 -1;38028 -1;38067 -1;34966 -1;35295 -1;35911 -1;36036 -1;39268 -1;39359 -1;40005 -1;40110 -1;39269 -1;39360 -1;40006 -1;40111 -1;40551 -1;40592 -1;40732 -1;40808 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09189 B11136.139;18890 B11136.172;19761 B11136.141;20954 B11136.173;21042 B11136.143;26653 B11136.174;27119 B11136.145;31018 B11136.175;31186 B11136.147;26654 B11136.176;27120 B11136.149;31019 B11136.177;31187 B11136.151;35651 B11136.178;36910 B11136.153;38028 B11136.179;38067 B11136.155;34966 B11136.180;35295 B11136.157;35911 B11136.181;36036 B11136.159;39268 B11136.182;39359 B11136.161;40005 B11136.183;40110 B11136.163;39269 B11136.184;39360 B11136.165;40006 B11136.185;40111 B11136.167;40551 B11136.186;40592 B11136.169;40732 B11136.187;40808 B11136.171"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09184 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1045269) 67108864, degreeTerms% "09184 1;09188 -1;19336 -1;19803 -1;20954 -1;21042 -1;26840 -1;27197 -1;31018 -1;31186 -1;26851 -1;27199 -1;31019 -1;31187 -1;36865 -1;36966 -1;38028 -1;38067 -1;35196 -1;35346 -1;35911 -1;36036 -1;39437 -1;39528 -1;40005 -1;40110 -1;39438 -1;39529 -1;40006 -1;40111 -1;40626 -1;40663 -1;40732 -1;40808 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09188 B11136.139;19336 B11136.188;19803 B11136.142;20954 B11136.173;21042 B11136.143;26840 B11136.189;27197 B11136.146;31018 B11136.175;31186 B11136.147;26851 B11136.190;27199 B11136.150;31019 B11136.177;31187 B11136.151;36865 B11136.191;36966 B11136.208;38028 B11136.179;38067 B11136.155;35196 B11136.192;35346 B11136.158;35911 B11136.181;36036 B11136.159;39437 B11136.193;39528 B11136.162;40005 B11136.183;40110 B11136.163;39438 B11136.194;39529 B11136.166;40006 B11136.185;40111 B11136.167;40626 B11136.195;40663 B11136.170;40732 B11136.187;40808 B11136.171"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11152
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11168

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09184 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1516041) 67108864, degreeTerms% "09184 1;09187 -1;22548 -1;23011 -1;26653 -1;27119 -1;26840 -1;27197 -1;31018 -1;31186 -1;28927 -1;30587 -1;35651 -1;36910 -1;36865 -1;36966 -1;38028 -1;38067 -1;38495 -1;38545 -1;39268 -1;39359 -1;39437 -1;39528 -1;40005 -1;40110 -1;40366 -1;40421 -1;40551 -1;40592 -1;40626 -1;40663 -1;40732 -1;40808 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09187 B11136.139;22548 B11136.197;23011 B11136.144;26653 B11136.174;27119 B11136.145;26840 B11136.189;27197 B11136.146;31018 B11136.175;31186 B11136.147;28927 B11136.198;30587 B11136.152;35651 B11136.178;36910 B11136.153;36865 B11136.191;36966 B11136.208;38028 B11136.179;38067 B11136.155;38495 B11136.199;38545 B11136.160;39268 B11136.182;39359 B11136.161;39437 B11136.193;39528 B11136.162;40005 B11136.183;40110 B11136.163;40366 B11136.200;40421 B11136.168;40551 B11136.186;40592 B11136.169;40626 B11136.195;40663 B11136.170;40732 B11136.187;40808 B11136.171"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09184 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2355989) 67108864, degreeTerms% "09184 1;09186 -1;22554 -1;23022 -1;26654 -1;27120 -1;26851 -1;27199 -1;31019 -1;31187 -1;28927 -1;30587 -1;35651 -1;36910 -1;36865 -1;36966 -1;38028 -1;38067 -1;38496 -1;38546 -1;39269 -1;39360 -1;39438 -1;39529 -1;40006 -1;40111 -1;40366 -1;40421 -1;40551 -1;40592 -1;40626 -1;40663 -1;40732 -1;40808 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09186 B11136.139;22554 B11136.209;23022 B11136.148;26654 B11136.176;27120 B11136.149;26851 B11136.190;27199 B11136.150;31019 B11136.177;31187 B11136.151;28927 B11136.198;30587 B11136.152;35651 B11136.178;36910 B11136.153;36865 B11136.191;36966 B11136.208;38028 B11136.179;38067 B11136.155;38496 B11136.202;38546 B11136.164;39269 B11136.184;39360 B11136.165;39438 B11136.194;39529 B11136.166;40006 B11136.185;40111 B11136.167;40366 B11136.200;40421 B11136.168;40551 B11136.186;40592 B11136.169;40626 B11136.195;40663 B11136.170;40732 B11136.187;40808 B11136.171"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09184 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1940857) 67108864, degreeTerms% "09184 1;09185 -1;34718 -1;34801 -1;34966 -1;35295 -1;35196 -1;35346 -1;35911 -1;36036 -1;38495 -1;38545 -1;39268 -1;39359 -1;39437 -1;39528 -1;40005 -1;40110 -1;38496 -1;38546 -1;39269 -1;39360 -1;39438 -1;39529 -1;40006 -1;40111 -1;40366 -1;40421 -1;40551 -1;40592 -1;40626 -1;40663 -1;40732 -1;40808 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09185 B11136.139;34718 B11136.201;34801 B11136.156;34966 B11136.180;35295 B11136.157;35196 B11136.192;35346 B11136.158;35911 B11136.181;36036 B11136.159;38495 B11136.199;38545 B11136.160;39268 B11136.182;39359 B11136.161;39437 B11136.193;39528 B11136.162;40005 B11136.183;40110 B11136.163;38496 B11136.202;38546 B11136.164;39269 B11136.184;39360 B11136.165;39438 B11136.194;39529 B11136.166;40006 B11136.185;40111 B11136.167;40366 B11136.200;40421 B11136.168;40551 B11136.186;40592 B11136.169;40626 B11136.195;40663 B11136.170;40732 B11136.187;40808 B11136.171"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09191 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-973385) 67108864, degreeTerms% "09191 1;09196 -1;17869 -1;19763 -1;19805 -1;21043 -1;23024 -2;27122 -2;27200 -2;31188 -2;30599 -1;36912 -1;36967 -1;38068 -1;34800 -1;35294 -1;35345 -1;36035 -1;38547 -2;39361 -2;39530 -2;40112 -2;40422 -1;40593 -1;40664 -1;40809 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09196 B11136.139;17869 B11136.140;19763 B11136.141;19805 B11136.142;21043 B11136.143;23024 B11136.144;27122 B11136.145;27200 B11136.146;31188 B11136.147;23024 B11136.148;27122 B11136.149;27200 B11136.150;31188 B11136.151;30599 B11136.152;36912 B11136.153;36967 B11136.154;38068 B11136.155;34800 B11136.156;35294 B11136.157;35345 B11136.158;36035 B11136.159;38547 B11136.160;39361 B11136.161;39530 B11136.162;40112 B11136.163;38547 B11136.164;39361 B11136.165;39530 B11136.166;40112 B11136.167;40422 B11136.168;40593 B11136.169;40664 B11136.170;40809 B11136.171"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09191 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-181975) 33554432, degreeTerms% "09191 1;09195 -1;18891 -1;19763 -1;20955 -1;21043 -1;26655 -2;27122 -2;31020 -2;31188 -2;35653 -1;36912 -1;38029 -1;38068 -1;34965 -1;35294 -1;35910 -1;36035 -1;39270 -2;39361 -2;40007 -2;40112 -2;40552 -1;40593 -1;40733 -1;40809 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09195 B11136.139;18891 B11136.172;19763 B11136.141;20955 B11136.173;21043 B11136.143;26655 B11136.174;27122 B11136.145;31020 B11136.175;31188 B11136.147;26655 B11136.176;27122 B11136.149;31020 B11136.177;31188 B11136.151;35653 B11136.178;36912 B11136.153;38029 B11136.179;38068 B11136.155;34965 B11136.180;35294 B11136.157;35910 B11136.181;36035 B11136.159;39270 B11136.182;39361 B11136.161;40007 B11136.183;40112 B11136.163;39270 B11136.184;39361 B11136.165;40007 B11136.185;40112 B11136.167;40552 B11136.186;40593 B11136.169;40733 B11136.187;40809 B11136.171"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09191 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-636819) 67108864, degreeTerms% "09191 1;09194 -1;19337 -1;19805 -1;20955 -1;21043 -1;26852 -2;27200 -2;31020 -2;31188 -2;36876 -1;36967 -1;38029 -1;38068 -1;35195 -1;35345 -1;35910 -1;36035 -1;39439 -2;39530 -2;40007 -2;40112 -2;40627 -1;40664 -1;40733 -1;40809 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09194 B11136.139;19337 B11136.188;19805 B11136.142;20955 B11136.173;21043 B11136.143;26852 B11136.189;27200 B11136.146;31020 B11136.175;31188 B11136.147;26852 B11136.190;27200 B11136.150;31020 B11136.177;31188 B11136.151;36876 B11136.191;36967 B11136.154;38029 B11136.179;38068 B11136.155;35195 B11136.192;35345 B11136.158;35910 B11136.181;36035 B11136.159;39439 B11136.193;39530 B11136.162;40007 B11136.183;40112 B11136.163;39439 B11136.194;39530 B11136.166;40007 B11136.185;40112 B11136.167;40627 B11136.195;40664 B11136.170;40733 B11136.187;40809 B11136.171"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09191 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (36657) 16777216, degreeTerms% "09191 1;09193 -1;22555 -1;23024 -1;26655 -1;27122 -1;26852 -1;27200 -1;31020 -1;31188 -1;28952 -1;30599 -1;35653 -1;36912 -1;36876 -1;36967 -1;38029 -1;38068 -1;38497 -1;38547 -1;39270 -1;39361 -1;39439 -1;39530 -1;40007 -1;40112 -1;40367 -1;40422 -1;40552 -1;40593 -1;40627 -1;40664 -1;40733 -1;40809 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09193 B11136.196;22555 B11136.197;23024 B11136.144;26655 B11136.174;27122 B11136.145;26852 B11136.189;27200 B11136.146;31020 B11136.175;31188 B11136.147;28952 B11136.198;30599 B11136.152;35653 B11136.178;36912 B11136.153;36876 B11136.191;36967 B11136.154;38029 B11136.179;38068 B11136.155;38497 B11136.199;38547 B11136.160;39270 B11136.182;39361 B11136.161;39439 B11136.193;39530 B11136.162;40007 B11136.183;40112 B11136.163;40367 B11136.200;40422 B11136.168;40552 B11136.186;40593 B11136.169;40627 B11136.195;40664 B11136.170;40733 B11136.187;40809 B11136.171"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (36657) 16777216, degreeTerms% "09191 1;09193 -1;22555 -1;23024 -1;26655 -1;27122 -1;26852 -1;27200 -1;31020 -1;31188 -1;28952 -1;30599 -1;35653 -1;36912 -1;36876 -1;36967 -1;38029 -1;38068 -1;38497 -1;38547 -1;39270 -1;39361 -1;39439 -1;39530 -1;40007 -1;40112 -1;40367 -1;40422 -1;40552 -1;40593 -1;40627 -1;40664 -1;40733 -1;40809 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09191 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-940405) 33554432, degreeTerms% "09191 1;09192 -1;34717 -1;34800 -1;34965 -1;35294 -1;35195 -1;35345 -1;35910 -1;36035 -1;38497 -2;38547 -2;39270 -2;39361 -2;39439 -2;39530 -2;40007 -2;40112 -2;40367 -1;40422 -1;40552 -1;40593 -1;40627 -1;40664 -1;40733 -1;40809 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09192 B11136.139;34717 B11136.201;34800 B11136.156;34965 B11136.180;35294 B11136.157;35195 B11136.192;35345 B11136.158;35910 B11136.181;36035 B11136.159;38497 B11136.199;38547 B11136.160;39270 B11136.182;39361 B11136.161;39439 B11136.193;39530 B11136.162;40007 B11136.183;40112 B11136.163;38497 B11136.202;38547 B11136.164;39270 B11136.184;39361 B11136.165;39439 B11136.194;39530 B11136.166;40007 B11136.185;40112 B11136.167;40367 B11136.200;40422 B11136.168;40552 B11136.186;40593 B11136.169;40627 B11136.195;40664 B11136.170;40733 B11136.187;40809 B11136.171"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03540 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-585487) 67108864, degreeTerms% "03540 1;03542 -1;09202 -1;11266 -1;11504 -1;11839 -1;13707 -2;14897 -2;15157 -2;15518 -2;15247 -1;15579 -1;15804 -1;15840 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03542 B11136.107;09202 B11136.132;11266 B11136.125;11504 B11136.110;11839 B11136.111;13707 B11136.133;14897 B11136.127;15157 B11136.114;15518 B11136.115;13707 B11136.134;14897 B11136.129;15157 B11136.118;15518 B11136.119;15247 B11136.135;15579 B11136.131;15804 B11136.122;15840 B11136.123"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03540 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-463391) 33554432, degreeTerms% "03540 1;03546 -1;08487 -1;11266 -1;11265 -1;11839 -1;11349 -2;14897 -2;14895 -2;15518 -2;11866 -1;15579 -1;15577 -1;15840 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03546 B11136.107;08487 B11136.124;11265 B11136.109;11266 B11136.125;11839 B11136.111;11349 B11136.126;14895 B11136.113;14897 B11136.127;15518 B11136.115;11349 B11136.128;14895 B11136.117;14897 B11136.129;15518 B11136.119;11866 B11136.130;15577 B11136.121;15579 B11136.131;15840 B11136.123"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03540 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-363417) 67108864, degreeTerms% "03540 1;03543 -1;09200 -1;11504 -1;11265 -1;11839 -1;13704 -2;15157 -2;14895 -2;15518 -2;15245 -1;15804 -1;15577 -1;15840 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03543 B11136.107;09200 B11136.108;11265 B11136.109;11504 B11136.110;11839 B11136.111;13704 B11136.112;14895 B11136.113;15157 B11136.114;15518 B11136.115;13704 B11136.116;14895 B11136.117;15157 B11136.118;15518 B11136.119;15245 B11136.120;15577 B11136.121;15804 B11136.122;15840 B11136.123"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03540 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-142037) 16777216, degreeTerms% "03540 1;03541 -1;09327 -1;13707 -1;11349 -1;14897 -1;13704 -1;15157 -1;14895 -1;15518 -1;11603 -1;15247 -1;11866 -1;15579 -1;15245 -1;15804 -1;15577 -1;15840 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03541 B11136.136;09327 B11136.137;11349 B11136.126;13704 B11136.112;14895 B11136.113;13707 B11136.133;14897 B11136.127;15157 B11136.114;15518 B11136.115;11603 B11136.138;11866 B11136.130;15245 B11136.120;15577 B11136.121;15247 B11136.135;15579 B11136.131;15804 B11136.122;15840 B11136.123"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-142037) 16777216, degreeTerms% "03540 1;03541 -1;09327 -1;13707 -1;11349 -1;14897 -1;13704 -1;15157 -1;14895 -1;15518 -1;11603 -1;15247 -1;11866 -1;15579 -1;15245 -1;15804 -1;15577 -1;15840 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09197 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-611511) 67108864, degreeTerms% "09197 1;09202 -1;17870 -1;19764 -1;19806 -1;21044 -1;23028 -2;27124 -2;27201 -2;31189 -2;30603 -1;36915 -1;36968 -1;38070 -1;34802 -1;35296 -1;35347 -1;36037 -1;38550 -2;39365 -2;39534 -2;40117 -2;40425 -1;40597 -1;40668 -1;40810 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09202 B11136.139;17870 B11136.140;19764 B11136.141;19806 B11136.142;21044 B11136.143;23028 B11136.144;27124 B11136.145;27201 B11136.146;31189 B11136.147;23028 B11136.148;27124 B11136.149;27201 B11136.150;31189 B11136.151;30603 B11136.152;36915 B11136.153;36968 B11136.154;38070 B11136.155;34802 B11136.156;35296 B11136.157;35347 B11136.158;36037 B11136.159;38550 B11136.160;39365 B11136.161;39534 B11136.162;40117 B11136.163;38550 B11136.164;39365 B11136.165;39534 B11136.166;40117 B11136.167;40425 B11136.168;40597 B11136.169;40668 B11136.170;40810 B11136.171"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09197 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-156231) 33554432, degreeTerms% "09197 1;09201 -1;18887 -1;19764 -1;20956 -1;21044 -1;26657 -2;27124 -2;31021 -2;31189 -2;35650 -1;36915 -1;38030 -1;38070 -1;34962 -1;35296 -1;35912 -1;36037 -1;39274 -2;39365 -2;40012 -2;40117 -2;40556 -1;40597 -1;40734 -1;40810 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09201 B11136.139;18887 B11136.172;19764 B11136.141;20956 B11136.173;21044 B11136.143;26657 B11136.174;27124 B11136.145;31021 B11136.175;31189 B11136.147;26657 B11136.176;27124 B11136.149;31021 B11136.177;31189 B11136.151;35650 B11136.178;36915 B11136.153;38030 B11136.179;38070 B11136.155;34962 B11136.180;35296 B11136.157;35912 B11136.181;36037 B11136.159;39274 B11136.182;39365 B11136.161;40012 B11136.183;40117 B11136.163;39274 B11136.184;39365 B11136.165;40012 B11136.185;40117 B11136.167;40556 B11136.186;40597 B11136.169;40734 B11136.187;40810 B11136.171"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11168
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11184

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09197 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (482589) 67108864, degreeTerms% "09197 1;09200 -1;19338 -1;19806 -1;20956 -1;21044 -1;26854 -2;27201 -2;31021 -2;31189 -2;36878 -1;36968 -1;38030 -1;38070 -1;35197 -1;35347 -1;35912 -1;36037 -1;39443 -2;39534 -2;40012 -2;40117 -2;40631 -1;40668 -1;40734 -1;40810 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09200 B11136.139;19338 B11136.188;19806 B11136.142;20956 B11136.173;21044 B11136.143;26854 B11136.189;27201 B11136.146;31021 B11136.175;31189 B11136.147;26854 B11136.190;27201 B11136.150;31021 B11136.177;31189 B11136.151;36878 B11136.191;36968 B11136.154;38030 B11136.179;38070 B11136.155;35197 B11136.192;35347 B11136.158;35912 B11136.181;36037 B11136.159;39443 B11136.193;39534 B11136.162;40012 B11136.183;40117 B11136.163;39443 B11136.194;39534 B11136.166;40012 B11136.185;40117 B11136.167;40631 B11136.195;40668 B11136.170;40734 B11136.187;40810 B11136.171"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09197 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (69069) 33554432, degreeTerms% "09197 1;09199 -1;22559 -1;23028 -1;26657 -1;27124 -1;26854 -1;27201 -1;31021 -1;31189 -1;28953 -1;30603 -1;35650 -1;36915 -1;36878 -1;36968 -1;38030 -1;38070 -1;38500 -1;38550 -1;39274 -1;39365 -1;39443 -1;39534 -1;40012 -1;40117 -1;40370 -1;40425 -1;40556 -1;40597 -1;40631 -1;40668 -1;40734 -1;40810 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09199 B11136.196;22559 B11136.197;23028 B11136.144;26657 B11136.174;27124 B11136.145;26854 B11136.189;27201 B11136.146;31021 B11136.175;31189 B11136.147;28953 B11136.198;30603 B11136.152;35650 B11136.178;36915 B11136.153;36878 B11136.191;36968 B11136.154;38030 B11136.179;38070 B11136.155;38500 B11136.199;38550 B11136.160;39274 B11136.182;39365 B11136.161;39443 B11136.193;39534 B11136.162;40012 B11136.183;40117 B11136.163;40370 B11136.200;40425 B11136.168;40556 B11136.186;40597 B11136.169;40631 B11136.195;40668 B11136.170;40734 B11136.187;40810 B11136.171"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (69069) 33554432, degreeTerms% "09197 1;09199 -1;22559 -1;23028 -1;26657 -1;27124 -1;26854 -1;27201 -1;31021 -1;31189 -1;28953 -1;30603 -1;35650 -1;36915 -1;36878 -1;36968 -1;38030 -1;38070 -1;38500 -1;38550 -1;39274 -1;39365 -1;39443 -1;39534 -1;40012 -1;40117 -1;40370 -1;40425 -1;40556 -1;40597 -1;40631 -1;40668 -1;40734 -1;40810 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09197 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-253) 16384, degreeTerms% "09197 1;09198 -1;34719 -1;34802 -1;34962 -1;35296 -1;35197 -1;35347 -1;35912 -1;36037 -1;38500 -2;38550 -2;39274 -2;39365 -2;39443 -2;39534 -2;40012 -2;40117 -2;40370 -1;40425 -1;40556 -1;40597 -1;40631 -1;40668 -1;40734 -1;40810 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09198 B11136.139;34719 B11136.201;34802 B11136.156;34962 B11136.180;35296 B11136.157;35197 B11136.192;35347 B11136.158;35912 B11136.181;36037 B11136.159;38500 B11136.199;38550 B11136.160;39274 B11136.182;39365 B11136.161;39443 B11136.193;39534 B11136.162;40012 B11136.183;40117 B11136.163;38500 B11136.202;38550 B11136.164;39274 B11136.184;39365 B11136.165;39443 B11136.194;39534 B11136.166;40012 B11136.185;40117 B11136.167;40370 B11136.200;40425 B11136.168;40556 B11136.186;40597 B11136.169;40631 B11136.195;40668 B11136.170;40734 B11136.187;40810 B11136.171"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03551 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-187785) 8388608, degreeTerms% "03551 1;03553 -1;09209 -1;11273 -1;11524 -1;11845 -1;13686 -1;14890 -1;15182 -1;15525 -1;13714 -1;14904 -1;15189 -1;15531 -1;15179 -1;15523 -1;15809 -1;15845 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03553 B11136.107;09209 B11136.137;11273 B11136.126;13686 B11136.112;14890 B11136.113;13714 B11136.205;14904 B11136.210;15179 B11136.114;15523 B11136.115;11524 B11136.138;11845 B11136.130;15182 B11136.120;15525 B11136.121;15189 B11136.135;15531 B11136.131;15809 B11136.122;15845 B11136.123"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03551 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-385905) 67108864, degreeTerms% "03551 1;03559 -1;08492 -1;11273 -1;11311 -1;11845 -1;11271 -1;14890 -1;14901 -1;15525 -1;11310 -1;14904 -1;14964 -1;15531 -1;11843 -1;15523 -1;15528 -1;15845 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03559 B11136.107;08492 B11136.124;11271 B11136.109;11310 B11136.125;11843 B11136.111;11273 B11136.126;14890 B11136.113;14904 B11136.210;15523 B11136.115;11311 B11136.128;14901 B11136.117;14964 B11136.129;15528 B11136.119;11845 B11136.130;15525 B11136.121;15531 B11136.131;15845 B11136.123"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03551 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-72505) 4194304, degreeTerms% "03551 1;03552 -1;09308 -1;11524 -1;11311 -1;11845 -1;13710 -1;15182 -1;14901 -1;15525 -1;13811 -1;15189 -1;14964 -1;15531 -1;15184 -1;15809 -1;15528 -1;15845 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03552 B11136.107;09308 B11136.207;11311 B11136.128;13710 B11136.116;14901 B11136.117;13811 B11136.134;14964 B11136.129;15184 B11136.118;15528 B11136.119;11524 B11136.138;11845 B11136.130;15182 B11136.120;15525 B11136.121;15189 B11136.135;15531 B11136.131;15809 B11136.122;15845 B11136.123"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03551 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-875493) 67108864, degreeTerms% "03551 1;03556 -1;09206 -1;13686 -1;11271 -1;14890 -1;13710 -1;15182 -1;14901 -1;15525 -1;11521 -1;15179 -1;11843 -1;15523 -1;15184 -1;15809 -1;15528 -1;15845 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03556 B11136.107;09206 B11136.108;11271 B11136.109;11521 B11136.110;11843 B11136.111;13686 B11136.112;14890 B11136.113;15179 B11136.114;15523 B11136.115;13710 B11136.116;14901 B11136.117;15184 B11136.118;15528 B11136.119;15182 B11136.120;15525 B11136.121;15809 B11136.122;15845 B11136.123"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03551 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-410671) 33554432, degreeTerms% "03551 1;03555 -1;09307 -1;13714 -1;11310 -1;14904 -1;13811 -1;15189 -1;14964 -1;15531 -1;11521 -1;15179 -1;11843 -1;15523 -1;15184 -1;15809 -1;15528 -1;15845 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03555 B11136.107;09307 B11136.132;11310 B11136.125;11521 B11136.110;11843 B11136.111;13714 B11136.205;14904 B11136.210;15179 B11136.114;15523 B11136.115;13811 B11136.134;14964 B11136.129;15184 B11136.118;15528 B11136.119;15189 B11136.135;15531 B11136.131;15809 B11136.122;15845 B11136.123"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09203 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-248073) 67108864, degreeTerms% "09203 1;09209 -1;17871 -1;19765 -1;19809 -1;21045 -1;23025 -1;27123 -1;27205 -1;31190 -1;23029 -1;27125 -1;27206 -1;31191 -1;30600 -1;36913 -1;36971 -1;38071 -1;34803 -1;35298 -1;35350 -1;36039 -1;38551 -1;39366 -1;39537 -1;40118 -1;38552 -1;39367 -1;39538 -1;40119 -1;40426 -1;40598 -1;40670 -1;40811 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09209 B11136.139;17871 B11136.140;19765 B11136.141;19809 B11136.142;21045 B11136.143;23025 B11136.144;27123 B11136.145;27205 B11136.146;31190 B11136.147;23029 B11136.148;27125 B11136.149;27206 B11136.150;31191 B11136.151;30600 B11136.152;36913 B11136.153;36971 B11136.154;38071 B11136.155;34803 B11136.156;35298 B11136.157;35350 B11136.158;36039 B11136.159;38551 B11136.160;39366 B11136.161;39537 B11136.162;40118 B11136.163;38552 B11136.164;39367 B11136.165;39538 B11136.166;40119 B11136.167;40426 B11136.168;40598 B11136.169;40670 B11136.170;40811 B11136.171"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09203 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (116943) 33554432, degreeTerms% "09203 1;09208 -1;18888 -1;19765 -1;20957 -1;21045 -1;26656 -1;27123 -1;31022 -1;31190 -1;26658 -1;27125 -1;31024 -1;31191 -1;35642 -1;36913 -1;38031 -1;38071 -1;34964 -1;35298 -1;35914 -1;36039 -1;39275 -1;39366 -1;40013 -1;40118 -1;39276 -1;39367 -1;40014 -1;40119 -1;40557 -1;40598 -1;40735 -1;40811 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09208 B11136.139;18888 B11136.172;19765 B11136.141;20957 B11136.173;21045 B11136.143;26656 B11136.174;27123 B11136.145;31022 B11136.175;31190 B11136.147;26658 B11136.176;27125 B11136.149;31024 B11136.177;31191 B11136.151;35642 B11136.178;36913 B11136.153;38031 B11136.179;38071 B11136.155;34964 B11136.180;35298 B11136.157;35914 B11136.181;36039 B11136.159;39275 B11136.182;39366 B11136.161;40013 B11136.183;40118 B11136.163;39276 B11136.184;39367 B11136.165;40014 B11136.185;40119 B11136.167;40557 B11136.186;40598 B11136.169;40735 B11136.187;40811 B11136.171"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09203 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (21639) 33554432, degreeTerms% "09203 1;09207 -1;19341 -1;19809 -1;20957 -1;21045 -1;26857 -1;27205 -1;31022 -1;31190 -1;26859 -1;27206 -1;31024 -1;31191 -1;36880 -1;36971 -1;38031 -1;38071 -1;35200 -1;35350 -1;35914 -1;36039 -1;39446 -1;39537 -1;40013 -1;40118 -1;39447 -1;39538 -1;40014 -1;40119 -1;40633 -1;40670 -1;40735 -1;40811 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09207 B11136.139;19341 B11136.188;19809 B11136.142;20957 B11136.173;21045 B11136.143;26857 B11136.189;27205 B11136.146;31022 B11136.175;31190 B11136.147;26859 B11136.190;27206 B11136.150;31024 B11136.177;31191 B11136.151;36880 B11136.191;36971 B11136.154;38031 B11136.179;38071 B11136.155;35200 B11136.192;35350 B11136.158;35914 B11136.181;36039 B11136.159;39446 B11136.193;39537 B11136.162;40013 B11136.183;40118 B11136.163;39447 B11136.194;39538 B11136.166;40014 B11136.185;40119 B11136.167;40633 B11136.195;40670 B11136.170;40735 B11136.187;40811 B11136.171"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09203 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (334165) 67108864, degreeTerms% "09203 1;09206 -1;22556 -1;23025 -1;26656 -1;27123 -1;26857 -1;27205 -1;31022 -1;31190 -1;28936 -1;30600 -1;35642 -1;36913 -1;36880 -1;36971 -1;38031 -1;38071 -1;38501 -1;38551 -1;39275 -1;39366 -1;39446 -1;39537 -1;40013 -1;40118 -1;40371 -1;40426 -1;40557 -1;40598 -1;40633 -1;40670 -1;40735 -1;40811 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09206 B11136.139;22556 B11136.197;23025 B11136.144;26656 B11136.174;27123 B11136.145;26857 B11136.189;27205 B11136.146;31022 B11136.175;31190 B11136.147;28936 B11136.198;30600 B11136.152;35642 B11136.178;36913 B11136.153;36880 B11136.191;36971 B11136.154;38031 B11136.179;38071 B11136.155;38501 B11136.211;38551 B11136.160;39275 B11136.182;39366 B11136.161;39446 B11136.193;39537 B11136.162;40013 B11136.183;40118 B11136.163;40371 B11136.200;40426 B11136.168;40557 B11136.186;40598 B11136.169;40633 B11136.195;40670 B11136.170;40735 B11136.187;40811 B11136.171"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09203 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (117) 16384, degreeTerms% "09203 1;09205 -1;22560 -1;23029 -1;26658 -1;27125 -1;26859 -1;27206 -1;31024 -1;31191 -1;28936 -1;30600 -1;35642 -1;36913 -1;36880 -1;36971 -1;38031 -1;38071 -1;38502 -1;38552 -1;39276 -1;39367 -1;39447 -1;39538 -1;40014 -1;40119 -1;40371 -1;40426 -1;40557 -1;40598 -1;40633 -1;40670 -1;40735 -1;40811 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09205 B11136.139;22560 B11136.209;23029 B11136.148;26658 B11136.176;27125 B11136.149;26859 B11136.190;27206 B11136.150;31024 B11136.177;31191 B11136.151;28936 B11136.198;30600 B11136.152;35642 B11136.178;36913 B11136.153;36880 B11136.191;36971 B11136.154;38031 B11136.179;38071 B11136.155;38502 B11136.202;38552 B11136.164;39276 B11136.184;39367 B11136.165;39447 B11136.194;39538 B11136.166;40014 B11136.185;40119 B11136.167;40371 B11136.200;40426 B11136.168;40557 B11136.186;40598 B11136.169;40633 B11136.195;40670 B11136.170;40735 B11136.187;40811 B11136.171"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09203 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (597905) 67108864, degreeTerms% "09203 1;09204 -1;34720 -1;34803 -1;34964 -1;35298 -1;35200 -1;35350 -1;35914 -1;36039 -1;38501 -1;38551 -1;39275 -1;39366 -1;39446 -1;39537 -1;40013 -1;40118 -1;38502 -1;38552 -1;39276 -1;39367 -1;39447 -1;39538 -1;40014 -1;40119 -1;40371 -1;40426 -1;40557 -1;40598 -1;40633 -1;40670 -1;40735 -1;40811 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09204 B11136.139;34720 B11136.201;34803 B11136.156;34964 B11136.180;35298 B11136.157;35200 B11136.192;35350 B11136.158;35914 B11136.181;36039 B11136.159;38501 B11136.211;38551 B11136.160;39275 B11136.182;39366 B11136.161;39446 B11136.193;39537 B11136.162;40013 B11136.183;40118 B11136.163;38502 B11136.202;38552 B11136.164;39276 B11136.184;39367 B11136.165;39447 B11136.194;39538 B11136.166;40014 B11136.185;40119 B11136.167;40371 B11136.200;40426 B11136.168;40557 B11136.186;40598 B11136.169;40633 B11136.195;40670 B11136.170;40735 B11136.187;40811 B11136.171"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03592 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3444311) 67108864, degreeTerms% "03592 1;03596 -1;09216 -1;11299 -1;11511 -1;11857 -1;13693 -1;14939 -1;15161 -1;15551 -1;13721 -1;14953 -1;15175 -1;15557 -1;15223 -1;15599 -1;15818 -1;15872 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03596 B11136.107;09216 B11136.108;11299 B11136.109;11511 B11136.110;11857 B11136.111;13693 B11136.112;14939 B11136.113;15161 B11136.212;15551 B11136.115;13721 B11136.116;14953 B11136.117;15175 B11136.118;15557 B11136.119;15223 B11136.203;15599 B11136.121;15818 B11136.213;15872 B11136.123"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11184
end
end

/- ENReplay.Batches.Degree.B0175 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows11200

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03592 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-5961543) 67108864, degreeTerms% "03592 1;03601 -1;08512 -1;11299 -1;11324 -1;11857 -1;11370 -1;14939 -1;14977 -1;15551 -1;11391 -1;14953 -1;14984 -1;15557 -1;11878 -1;15599 -1;15615 -1;15872 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03601 B11136.107;08512 B11136.124;11299 B11136.109;11324 B11136.125;11857 B11136.111;11370 B11136.126;14939 B11136.113;14977 B11136.127;15551 B11136.115;11391 B11136.128;14953 B11136.117;14984 B11136.129;15557 B11136.119;11878 B11136.130;15599 B11136.121;15615 B11136.131;15872 B11136.123"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03592 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-331721) 33554432, degreeTerms% "03592 1;03595 -1;09241 -1;11511 -1;11324 -1;11857 -1;13652 -1;15161 -1;14977 -1;15551 -1;13751 -1;15175 -1;14984 -1;15557 -1;15192 -1;15818 -1;15615 -1;15872 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03595 B11136.107;09241 B11136.132;11324 B11136.125;11511 B11136.110;11857 B11136.111;13652 B11136.133;14977 B11136.127;15161 B11136.212;15551 B11136.115;13751 B11136.134;14984 B11136.129;15175 B11136.118;15557 B11136.119;15192 B11136.206;15615 B11136.131;15818 B11136.213;15872 B11136.123"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03592 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-417991) 33554432, degreeTerms% "03592 1;03594 -1;09253 -1;13693 -1;11370 -1;14939 -1;13652 -1;15161 -1;14977 -1;15551 -1;11572 -1;15223 -1;11878 -1;15599 -1;15192 -1;15818 -1;15615 -1;15872 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03594 B11136.107;09253 B11136.214;11370 B11136.126;13693 B11136.112;14939 B11136.113;13652 B11136.133;14977 B11136.127;15161 B11136.212;15551 B11136.115;11572 B11136.215;11878 B11136.130;15223 B11136.203;15599 B11136.121;15192 B11136.206;15615 B11136.131;15818 B11136.213;15872 B11136.123"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03592 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1280687) 67108864, degreeTerms% "03592 1;03593 -1;09341 -1;13721 -1;11391 -1;14953 -1;13751 -1;15175 -1;14984 -1;15557 -1;11572 -1;15223 -1;11878 -1;15599 -1;15192 -1;15818 -1;15615 -1;15872 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03593 B11136.107;09341 B11136.207;11391 B11136.128;13721 B11136.116;14953 B11136.117;13751 B11136.134;14984 B11136.129;15175 B11136.118;15557 B11136.119;11572 B11136.215;11878 B11136.130;15223 B11136.203;15599 B11136.121;15192 B11136.206;15615 B11136.131;15818 B11136.213;15872 B11136.123"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09210 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2020605) 67108864, degreeTerms% "09210 1;09216 -1;17872 -1;19767 -1;19807 -1;21046 -1;23026 -1;27127 -1;27202 -1;31192 -1;23030 -1;27129 -1;27204 -1;31193 -1;30601 -1;36917 -1;36970 -1;38074 -1;34804 -1;35299 -1;35349 -1;36041 -1;38553 -1;39368 -1;39535 -1;40120 -1;38554 -1;39369 -1;39536 -1;40121 -1;40427 -1;40599 -1;40669 -1;40812 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09216 B11136.139;17872 B11136.140;19767 B11136.141;19807 B11136.142;21046 B11136.143;23026 B11136.144;27127 B11136.145;27202 B11136.146;31192 B11136.147;23030 B11136.148;27129 B11136.149;27204 B11136.150;31193 B11136.151;30601 B11136.152;36917 B11136.153;36970 B11136.154;38074 B11136.155;34804 B11136.156;35299 B11136.157;35349 B11136.158;36041 B11136.159;38553 B11136.160;39368 B11136.161;39535 B11136.162;40120 B11136.163;38554 B11136.164;39369 B11136.165;39536 B11136.166;40121 B11136.167;40427 B11136.168;40599 B11136.169;40669 B11136.170;40812 B11136.171"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09210 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-262561) 67108864, degreeTerms% "09210 1;09215 -1;18892 -1;19767 -1;20959 -1;21046 -1;26660 -1;27127 -1;31025 -1;31192 -1;26662 -1;27129 -1;31027 -1;31193 -1;35652 -1;36917 -1;38033 -1;38074 -1;34967 -1;35299 -1;35916 -1;36041 -1;39277 -1;39368 -1;40015 -1;40120 -1;39278 -1;39369 -1;40016 -1;40121 -1;40558 -1;40599 -1;40736 -1;40812 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09215 B11136.139;18892 B11136.172;19767 B11136.141;20959 B11136.173;21046 B11136.143;26660 B11136.174;27127 B11136.145;31025 B11136.175;31192 B11136.147;26662 B11136.176;27129 B11136.149;31027 B11136.177;31193 B11136.151;35652 B11136.178;36917 B11136.153;38033 B11136.179;38074 B11136.155;34967 B11136.180;35299 B11136.157;35916 B11136.181;36041 B11136.159;39277 B11136.182;39368 B11136.161;40015 B11136.183;40120 B11136.163;39278 B11136.184;39369 B11136.165;40016 B11136.185;40121 B11136.167;40558 B11136.186;40599 B11136.169;40736 B11136.187;40812 B11136.171"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09210 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-630755) 33554432, degreeTerms% "09210 1;09214 -1;19339 -1;19807 -1;20959 -1;21046 -1;26853 -1;27202 -1;31025 -1;31192 -1;26855 -1;27204 -1;31027 -1;31193 -1;36877 -1;36970 -1;38033 -1;38074 -1;35199 -1;35349 -1;35916 -1;36041 -1;39444 -1;39535 -1;40015 -1;40120 -1;39445 -1;39536 -1;40016 -1;40121 -1;40632 -1;40669 -1;40736 -1;40812 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09214 B11136.139;19339 B11136.188;19807 B11136.142;20959 B11136.173;21046 B11136.143;26853 B11136.189;27202 B11136.146;31025 B11136.175;31192 B11136.147;26855 B11136.190;27204 B11136.150;31027 B11136.177;31193 B11136.151;36877 B11136.191;36970 B11136.154;38033 B11136.179;38074 B11136.155;35199 B11136.192;35349 B11136.158;35916 B11136.181;36041 B11136.159;39444 B11136.193;39535 B11136.162;40015 B11136.183;40120 B11136.163;39445 B11136.194;39536 B11136.166;40016 B11136.185;40121 B11136.167;40632 B11136.195;40669 B11136.170;40736 B11136.187;40812 B11136.171"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09210 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1409375) 67108864, degreeTerms% "09210 1;09213 -1;22557 -1;23026 -1;26660 -1;27127 -1;26853 -1;27202 -1;31025 -1;31192 -1;28943 -1;30601 -1;35652 -1;36917 -1;36877 -1;36970 -1;38033 -1;38074 -1;38503 -1;38553 -1;39277 -1;39368 -1;39444 -1;39535 -1;40015 -1;40120 -1;40372 -1;40427 -1;40558 -1;40599 -1;40632 -1;40669 -1;40736 -1;40812 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09213 B11136.139;22557 B11136.197;23026 B11136.144;26660 B11136.174;27127 B11136.145;26853 B11136.189;27202 B11136.146;31025 B11136.175;31192 B11136.147;28943 B11136.198;30601 B11136.152;35652 B11136.178;36917 B11136.153;36877 B11136.191;36970 B11136.154;38033 B11136.179;38074 B11136.155;38503 B11136.199;38553 B11136.160;39277 B11136.182;39368 B11136.161;39444 B11136.193;39535 B11136.162;40015 B11136.183;40120 B11136.163;40372 B11136.200;40427 B11136.168;40558 B11136.186;40599 B11136.169;40632 B11136.195;40669 B11136.170;40736 B11136.187;40812 B11136.171"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09210 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1128075) 67108864, degreeTerms% "09210 1;09212 -1;22561 -1;23030 -1;26662 -1;27129 -1;26855 -1;27204 -1;31027 -1;31193 -1;28943 -1;30601 -1;35652 -1;36917 -1;36877 -1;36970 -1;38033 -1;38074 -1;38504 -1;38554 -1;39278 -1;39369 -1;39445 -1;39536 -1;40016 -1;40121 -1;40372 -1;40427 -1;40558 -1;40599 -1;40632 -1;40669 -1;40736 -1;40812 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09212 B11136.139;22561 B11136.209;23030 B11136.148;26662 B11136.176;27129 B11136.149;26855 B11136.190;27204 B11136.150;31027 B11136.177;31193 B11136.151;28943 B11136.198;30601 B11136.152;35652 B11136.178;36917 B11136.153;36877 B11136.191;36970 B11136.154;38033 B11136.179;38074 B11136.155;38504 B11136.202;38554 B11136.164;39278 B11136.184;39369 B11136.165;39445 B11136.194;39536 B11136.166;40016 B11136.185;40121 B11136.167;40372 B11136.200;40427 B11136.168;40558 B11136.186;40599 B11136.169;40632 B11136.195;40669 B11136.170;40736 B11136.187;40812 B11136.171"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09210 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-350655) 67108864, degreeTerms% "09210 1;09211 -1;34721 -1;34804 -1;34967 -1;35299 -1;35199 -1;35349 -1;35916 -1;36041 -1;38503 -1;38553 -1;39277 -1;39368 -1;39444 -1;39535 -1;40015 -1;40120 -1;38504 -1;38554 -1;39278 -1;39369 -1;39445 -1;39536 -1;40016 -1;40121 -1;40372 -1;40427 -1;40558 -1;40599 -1;40632 -1;40669 -1;40736 -1;40812 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09211 B11136.139;34721 B11136.201;34804 B11136.156;34967 B11136.180;35299 B11136.157;35199 B11136.192;35349 B11136.158;35916 B11136.181;36041 B11136.159;38503 B11136.199;38553 B11136.160;39277 B11136.182;39368 B11136.161;39444 B11136.193;39535 B11136.162;40015 B11136.183;40120 B11136.163;38504 B11136.202;38554 B11136.164;39278 B11136.184;39369 B11136.165;39445 B11136.194;39536 B11136.166;40016 B11136.185;40121 B11136.167;40372 B11136.200;40427 B11136.168;40558 B11136.186;40599 B11136.169;40632 B11136.195;40669 B11136.170;40736 B11136.187;40812 B11136.171"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03606 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1793535) 67108864, degreeTerms% "03606 1;03608 -1;09223 -1;11426 -1;11531 -1;11886 -1;13627 -1;15048 -1;15132 -1;15637 -1;13728 -1;15074 -1;15203 -1;15681 -1;15130 -1;15635 -1;15801 -1;15877 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03608 B11136.107;09223 B11136.137;11426 B11136.126;13627 B11136.112;15048 B11136.113;13728 B11136.205;15074 B11136.210;15130 B11136.216;15635 B11136.115;11531 B11136.138;11886 B11136.130;15132 B11136.203;15637 B11136.121;15203 B11136.206;15681 B11136.131;15801 B11136.204;15877 B11136.123"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03606 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-362663) 33554432, degreeTerms% "03606 1;03614 -1;08526 -1;11426 -1;11472 -1;11886 -1;11424 -1;15048 -1;15071 -1;15637 -1;11471 -1;15074 -1;15123 -1;15681 -1;11884 -1;15635 -1;15678 -1;15877 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03614 B11136.107;08526 B11136.124;11424 B11136.109;11471 B11136.125;11884 B11136.111;11426 B11136.126;15048 B11136.113;15074 B11136.210;15635 B11136.115;11472 B11136.128;15071 B11136.117;15123 B11136.129;15678 B11136.119;11886 B11136.130;15637 B11136.121;15681 B11136.131;15877 B11136.123"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03606 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-631937) 67108864, degreeTerms% "03606 1;03607 -1;09349 -1;11531 -1;11472 -1;11886 -1;13724 -1;15132 -1;15071 -1;15637 -1;13823 -1;15203 -1;15123 -1;15681 -1;15199 -1;15801 -1;15678 -1;15877 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03607 B11136.107;09349 B11136.207;11472 B11136.128;13724 B11136.116;15071 B11136.117;13823 B11136.134;15123 B11136.129;15199 B11136.217;15678 B11136.119;11531 B11136.138;11886 B11136.130;15132 B11136.203;15637 B11136.121;15203 B11136.206;15681 B11136.131;15801 B11136.204;15877 B11136.123"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03606 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-34953) 2097152, degreeTerms% "03606 1;03611 -1;09220 -1;13627 -1;11424 -1;15048 -1;13724 -1;15132 -1;15071 -1;15637 -1;11528 -1;15130 -1;11884 -1;15635 -1;15199 -1;15801 -1;15678 -1;15877 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03611 B11136.107;09220 B11136.108;11424 B11136.109;11528 B11136.110;11884 B11136.111;13627 B11136.112;15048 B11136.113;15130 B11136.216;15635 B11136.115;13724 B11136.116;15071 B11136.117;15199 B11136.217;15678 B11136.119;15132 B11136.203;15637 B11136.121;15801 B11136.204;15877 B11136.123"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03606 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1210465) 67108864, degreeTerms% "03606 1;03610 -1;09348 -1;13728 -1;11471 -1;15074 -1;13823 -1;15203 -1;15123 -1;15681 -1;11528 -1;15130 -1;11884 -1;15635 -1;15199 -1;15801 -1;15678 -1;15877 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03610 B11136.107;09348 B11136.132;11471 B11136.125;11528 B11136.110;11884 B11136.111;13728 B11136.205;15074 B11136.210;15130 B11136.216;15635 B11136.115;13823 B11136.134;15123 B11136.129;15199 B11136.217;15678 B11136.119;15203 B11136.206;15681 B11136.131;15801 B11136.204;15877 B11136.123"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09217 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-388979) 33554432, degreeTerms% "09217 1;09223 -1;17873 -1;19768 -1;19810 -1;21047 -1;23010 -1;27130 -1;27196 -1;31195 -1;23031 -1;27141 -1;27208 -1;31207 -1;30585 -1;36918 -1;36964 -1;38075 -1;34813 -1;35316 -1;35367 -1;36060 -1;38555 -1;39370 -1;39539 -1;40122 -1;38565 -1;39381 -1;39550 -1;40134 -1;40428 -1;40600 -1;40671 -1;40813 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09223 B11136.139;17873 B11136.140;19768 B11136.141;19810 B11136.142;21047 B11136.143;23010 B11136.144;27130 B11136.145;27196 B11136.218;31195 B11136.147;23031 B11136.148;27141 B11136.149;27208 B11136.219;31207 B11136.151;30585 B11136.152;36918 B11136.153;36964 B11136.208;38075 B11136.155;34813 B11136.156;35316 B11136.157;35367 B11136.158;36060 B11136.159;38555 B11136.160;39370 B11136.161;39539 B11136.162;40122 B11136.163;38565 B11136.164;39381 B11136.165;39550 B11136.166;40134 B11136.167;40428 B11136.168;40600 B11136.169;40671 B11136.170;40813 B11136.171"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11200
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11216

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09217 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-308645) 16777216, degreeTerms% "09217 1;09222 -1;18911 -1;19768 -1;20961 -1;21047 -1;26663 -1;27130 -1;31029 -1;31195 -1;26673 -1;27141 -1;31040 -1;31207 -1;35660 -1;36918 -1;38034 -1;38075 -1;34994 -1;35316 -1;35926 -1;36060 -1;39279 -1;39370 -1;40017 -1;40122 -1;39290 -1;39381 -1;40029 -1;40134 -1;40559 -1;40600 -1;40737 -1;40813 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09222 B11136.139;18911 B11136.172;19768 B11136.141;20961 B11136.173;21047 B11136.143;26663 B11136.174;27130 B11136.145;31029 B11136.175;31195 B11136.147;26673 B11136.176;27141 B11136.149;31040 B11136.177;31207 B11136.151;35660 B11136.178;36918 B11136.153;38034 B11136.179;38075 B11136.155;34994 B11136.180;35316 B11136.157;35926 B11136.181;36060 B11136.159;39279 B11136.182;39370 B11136.161;40017 B11136.183;40122 B11136.163;39290 B11136.184;39381 B11136.165;40029 B11136.185;40134 B11136.167;40559 B11136.186;40600 B11136.169;40737 B11136.187;40813 B11136.171"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09217 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-183643) 33554432, degreeTerms% "09217 1;09221 -1;19342 -1;19810 -1;20961 -1;21047 -1;26839 -1;27196 -1;31029 -1;31195 -1;26860 -1;27208 -1;31040 -1;31207 -1;36863 -1;36964 -1;38034 -1;38075 -1;35208 -1;35367 -1;35926 -1;36060 -1;39448 -1;39539 -1;40017 -1;40122 -1;39459 -1;39550 -1;40029 -1;40134 -1;40634 -1;40671 -1;40737 -1;40813 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09221 B11136.139;19342 B11136.188;19810 B11136.142;20961 B11136.173;21047 B11136.143;26839 B11136.189;27196 B11136.218;31029 B11136.175;31195 B11136.147;26860 B11136.190;27208 B11136.219;31040 B11136.177;31207 B11136.151;36863 B11136.191;36964 B11136.208;38034 B11136.179;38075 B11136.155;35208 B11136.192;35367 B11136.158;35926 B11136.181;36060 B11136.159;39448 B11136.193;39539 B11136.162;40017 B11136.183;40122 B11136.163;39459 B11136.194;39550 B11136.166;40029 B11136.185;40134 B11136.167;40634 B11136.195;40671 B11136.170;40737 B11136.187;40813 B11136.171"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09217 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-359121) 67108864, degreeTerms% "09217 1;09220 -1;22547 -1;23010 -1;26663 -1;27130 -1;26839 -1;27196 -1;31029 -1;31195 -1;28919 -1;30585 -1;35660 -1;36918 -1;36863 -1;36964 -1;38034 -1;38075 -1;38505 -1;38555 -1;39279 -1;39370 -1;39448 -1;39539 -1;40017 -1;40122 -1;40373 -1;40428 -1;40559 -1;40600 -1;40634 -1;40671 -1;40737 -1;40813 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09220 B11136.139;22547 B11136.197;23010 B11136.144;26663 B11136.174;27130 B11136.145;26839 B11136.189;27196 B11136.218;31029 B11136.175;31195 B11136.147;28919 B11136.198;30585 B11136.152;35660 B11136.178;36918 B11136.153;36863 B11136.191;36964 B11136.208;38034 B11136.179;38075 B11136.155;38505 B11136.211;38555 B11136.160;39279 B11136.182;39370 B11136.161;39448 B11136.193;39539 B11136.162;40017 B11136.183;40122 B11136.163;40373 B11136.200;40428 B11136.168;40559 B11136.186;40600 B11136.169;40634 B11136.195;40671 B11136.170;40737 B11136.187;40813 B11136.171"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09217 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-59893) 16777216, degreeTerms% "09217 1;09219 -1;22562 -1;23031 -1;26673 -1;27141 -1;26860 -1;27208 -1;31040 -1;31207 -1;28919 -1;30585 -1;35660 -1;36918 -1;36863 -1;36964 -1;38034 -1;38075 -1;38511 -1;38565 -1;39290 -1;39381 -1;39459 -1;39550 -1;40029 -1;40134 -1;40373 -1;40428 -1;40559 -1;40600 -1;40634 -1;40671 -1;40737 -1;40813 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09219 B11136.139;22562 B11136.209;23031 B11136.148;26673 B11136.176;27141 B11136.149;26860 B11136.190;27208 B11136.219;31040 B11136.177;31207 B11136.151;28919 B11136.198;30585 B11136.152;35660 B11136.178;36918 B11136.153;36863 B11136.191;36964 B11136.208;38034 B11136.179;38075 B11136.155;38511 B11136.202;38565 B11136.164;39290 B11136.184;39381 B11136.165;39459 B11136.194;39550 B11136.166;40029 B11136.185;40134 B11136.167;40373 B11136.200;40428 B11136.168;40559 B11136.186;40600 B11136.169;40634 B11136.195;40671 B11136.170;40737 B11136.187;40813 B11136.171"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09217 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1638173) 67108864, degreeTerms% "09217 1;09218 -1;34729 -1;34813 -1;34994 -1;35316 -1;35208 -1;35367 -1;35926 -1;36060 -1;38505 -1;38555 -1;39279 -1;39370 -1;39448 -1;39539 -1;40017 -1;40122 -1;38511 -1;38565 -1;39290 -1;39381 -1;39459 -1;39550 -1;40029 -1;40134 -1;40373 -1;40428 -1;40559 -1;40600 -1;40634 -1;40671 -1;40737 -1;40813 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09218 B11136.139;34729 B11136.201;34813 B11136.156;34994 B11136.180;35316 B11136.157;35208 B11136.192;35367 B11136.158;35926 B11136.181;36060 B11136.159;38505 B11136.211;38555 B11136.160;39279 B11136.182;39370 B11136.161;39448 B11136.193;39539 B11136.162;40017 B11136.183;40122 B11136.163;38511 B11136.202;38565 B11136.164;39290 B11136.184;39381 B11136.165;39459 B11136.194;39550 B11136.166;40029 B11136.185;40134 B11136.167;40373 B11136.200;40428 B11136.168;40559 B11136.186;40600 B11136.169;40634 B11136.195;40671 B11136.170;40737 B11136.187;40813 B11136.171"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03623 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-169675) 16777216, degreeTerms% "03623 1;03626 -1;09229 -1;11432 -1;11537 -1;11892 -1;13641 -2;15055 -2;15144 -2;15650 -2;15156 -1;15655 -1;15806 -1;15882 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03626 B11136.107;09229 B11136.108;11432 B11136.109;11537 B11136.110;11892 B11136.111;13641 B11136.112;15055 B11136.113;15144 B11136.216;15650 B11136.115;13641 B11136.116;15055 B11136.117;15144 B11136.217;15650 B11136.119;15156 B11136.203;15655 B11136.121;15806 B11136.204;15882 B11136.123"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03623 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-739515) 67108864, degreeTerms% "03623 1;03630 -1;08532 -1;11432 -1;11478 -1;11892 -1;11444 -2;15055 -2;15097 -2;15650 -2;11896 -1;15655 -1;15684 -1;15882 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03630 B11136.107;08532 B11136.124;11432 B11136.109;11478 B11136.125;11892 B11136.111;11444 B11136.126;15055 B11136.113;15097 B11136.210;15650 B11136.115;11444 B11136.128;15055 B11136.117;15097 B11136.220;15650 B11136.119;11896 B11136.130;15655 B11136.121;15684 B11136.131;15882 B11136.123"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03623 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-685951) 33554432, degreeTerms% "03623 1;03625 -1;09355 -1;11537 -1;11478 -1;11892 -1;13764 -2;15144 -2;15097 -2;15650 -2;15211 -1;15806 -1;15684 -1;15882 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03625 B11136.107;09355 B11136.132;11478 B11136.125;11537 B11136.110;11892 B11136.111;13764 B11136.205;15097 B11136.210;15144 B11136.216;15650 B11136.115;13764 B11136.221;15097 B11136.220;15144 B11136.217;15650 B11136.119;15211 B11136.206;15684 B11136.131;15806 B11136.204;15882 B11136.123"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (1, 3), (1, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03623 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2045331) 67108864, degreeTerms% "03623 1;03624 -1;09261 -1;13641 -1;11444 -1;15055 -1;13764 -1;15144 -1;15097 -1;15650 -1;11548 -1;15156 -1;11896 -1;15655 -1;15211 -1;15806 -1;15684 -1;15882 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03624 B11136.136;09261 B11136.137;11444 B11136.126;13641 B11136.112;15055 B11136.113;13764 B11136.205;15097 B11136.210;15144 B11136.216;15650 B11136.115;11548 B11136.138;11896 B11136.130;15156 B11136.203;15655 B11136.121;15211 B11136.206;15684 B11136.131;15806 B11136.204;15882 B11136.123"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-2045331) 67108864, degreeTerms% "03623 1;03624 -1;09261 -1;13641 -1;11444 -1;15055 -1;13764 -1;15144 -1;15097 -1;15650 -1;11548 -1;15156 -1;11896 -1;15655 -1;15211 -1;15806 -1;15684 -1;15882 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09224 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-584385) 67108864, degreeTerms% "09224 1;09229 -1;17874 -1;19769 -1;19811 -1;21048 -1;23012 -2;27131 -2;27198 -2;31197 -2;30586 -1;36919 -1;36965 -1;38076 -1;34814 -1;35317 -1;35368 -1;36061 -1;38556 -2;39371 -2;39540 -2;40123 -2;40429 -1;40601 -1;40672 -1;40814 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09229 B11136.139;17874 B11136.140;19769 B11136.141;19811 B11136.142;21048 B11136.143;23012 B11136.144;27131 B11136.145;27198 B11136.218;31197 B11136.147;23012 B11136.148;27131 B11136.149;27198 B11136.219;31197 B11136.151;30586 B11136.152;36919 B11136.153;36965 B11136.208;38076 B11136.155;34814 B11136.156;35317 B11136.157;35368 B11136.158;36061 B11136.159;38556 B11136.160;39371 B11136.161;39540 B11136.162;40123 B11136.163;38556 B11136.164;39371 B11136.165;39540 B11136.166;40123 B11136.167;40429 B11136.168;40601 B11136.169;40672 B11136.170;40814 B11136.171"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09224 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-750601) 33554432, degreeTerms% "09224 1;09228 -1;18912 -1;19769 -1;20962 -1;21048 -1;26664 -2;27131 -2;31030 -2;31197 -2;35662 -1;36919 -1;38035 -1;38076 -1;34995 -1;35317 -1;35927 -1;36061 -1;39280 -2;39371 -2;40018 -2;40123 -2;40560 -1;40601 -1;40738 -1;40814 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09228 B11136.139;18912 B11136.172;19769 B11136.141;20962 B11136.173;21048 B11136.143;26664 B11136.174;27131 B11136.145;31030 B11136.175;31197 B11136.147;26664 B11136.176;27131 B11136.149;31030 B11136.177;31197 B11136.151;35662 B11136.178;36919 B11136.153;38035 B11136.179;38076 B11136.155;34995 B11136.180;35317 B11136.157;35927 B11136.181;36061 B11136.159;39280 B11136.182;39371 B11136.161;40018 B11136.183;40123 B11136.163;39280 B11136.184;39371 B11136.165;40018 B11136.185;40123 B11136.167;40560 B11136.186;40601 B11136.169;40738 B11136.187;40814 B11136.171"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09224 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-695205) 67108864, degreeTerms% "09224 1;09227 -1;19343 -1;19811 -1;20962 -1;21048 -1;26841 -2;27198 -2;31030 -2;31197 -2;36864 -1;36965 -1;38035 -1;38076 -1;35209 -1;35368 -1;35927 -1;36061 -1;39449 -2;39540 -2;40018 -2;40123 -2;40635 -1;40672 -1;40738 -1;40814 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09227 B11136.139;19343 B11136.188;19811 B11136.142;20962 B11136.173;21048 B11136.143;26841 B11136.189;27198 B11136.218;31030 B11136.175;31197 B11136.147;26841 B11136.190;27198 B11136.219;31030 B11136.177;31197 B11136.151;36864 B11136.191;36965 B11136.208;38035 B11136.179;38076 B11136.155;35209 B11136.192;35368 B11136.158;35927 B11136.181;36061 B11136.159;39449 B11136.193;39540 B11136.162;40018 B11136.183;40123 B11136.163;39449 B11136.194;39540 B11136.166;40018 B11136.185;40123 B11136.167;40635 B11136.195;40672 B11136.170;40738 B11136.187;40814 B11136.171"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09224 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-405775) 67108864, degreeTerms% "09224 1;09226 -1;22549 -1;23012 -1;26664 -1;27131 -1;26841 -1;27198 -1;31030 -1;31197 -1;28923 -1;30586 -1;35662 -1;36919 -1;36864 -1;36965 -1;38035 -1;38076 -1;38506 -1;38556 -1;39280 -1;39371 -1;39449 -1;39540 -1;40018 -1;40123 -1;40374 -1;40429 -1;40560 -1;40601 -1;40635 -1;40672 -1;40738 -1;40814 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09226 B11136.196;22549 B11136.197;23012 B11136.144;26664 B11136.174;27131 B11136.145;26841 B11136.189;27198 B11136.218;31030 B11136.175;31197 B11136.147;28923 B11136.198;30586 B11136.152;35662 B11136.178;36919 B11136.153;36864 B11136.191;36965 B11136.208;38035 B11136.179;38076 B11136.155;38506 B11136.199;38556 B11136.160;39280 B11136.182;39371 B11136.161;39449 B11136.193;39540 B11136.162;40018 B11136.183;40123 B11136.163;40374 B11136.200;40429 B11136.168;40560 B11136.186;40601 B11136.169;40635 B11136.195;40672 B11136.170;40738 B11136.187;40814 B11136.171"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-405775) 67108864, degreeTerms% "09224 1;09226 -1;22549 -1;23012 -1;26664 -1;27131 -1;26841 -1;27198 -1;31030 -1;31197 -1;28923 -1;30586 -1;35662 -1;36919 -1;36864 -1;36965 -1;38035 -1;38076 -1;38506 -1;38556 -1;39280 -1;39371 -1;39449 -1;39540 -1;40018 -1;40123 -1;40374 -1;40429 -1;40560 -1;40601 -1;40635 -1;40672 -1;40738 -1;40814 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09224 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3205497) 67108864, degreeTerms% "09224 1;09225 -1;34730 -1;34814 -1;34995 -1;35317 -1;35209 -1;35368 -1;35927 -1;36061 -1;38506 -2;38556 -2;39280 -2;39371 -2;39449 -2;39540 -2;40018 -2;40123 -2;40374 -1;40429 -1;40560 -1;40601 -1;40635 -1;40672 -1;40738 -1;40814 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09225 B11136.139;34730 B11136.201;34814 B11136.156;34995 B11136.180;35317 B11136.157;35209 B11136.192;35368 B11136.158;35927 B11136.181;36061 B11136.159;38506 B11136.199;38556 B11136.160;39280 B11136.182;39371 B11136.161;39449 B11136.193;39540 B11136.162;40018 B11136.183;40123 B11136.163;38506 B11136.202;38556 B11136.164;39280 B11136.184;39371 B11136.165;39449 B11136.194;39540 B11136.166;40018 B11136.185;40123 B11136.167;40374 B11136.200;40429 B11136.168;40560 B11136.186;40601 B11136.169;40635 B11136.195;40672 B11136.170;40738 B11136.187;40814 B11136.171"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11216
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11232

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09230 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-359247) 67108864, degreeTerms% "09230 1;09236 -1;17875 -1;19771 -1;19813 -1;21049 -1;23014 -1;27133 -1;27200 -1;31198 -1;23033 -1;27143 -1;27210 -1;31208 -1;30589 -1;36921 -1;36967 -1;38077 -1;34808 -1;35310 -1;35361 -1;36053 -1;38557 -1;39372 -1;39541 -1;40124 -1;38566 -1;39382 -1;39551 -1;40135 -1;40430 -1;40602 -1;40673 -1;40815 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09236 B11136.139;17875 B11136.140;19771 B11136.141;19813 B11136.142;21049 B11136.143;23014 B11136.144;27133 B11136.145;27200 B11136.218;31198 B11136.147;23033 B11136.148;27143 B11136.149;27210 B11136.219;31208 B11136.151;30589 B11136.152;36921 B11136.153;36967 B11136.208;38077 B11136.155;34808 B11136.156;35310 B11136.157;35361 B11136.158;36053 B11136.159;38557 B11136.160;39372 B11136.161;39541 B11136.162;40124 B11136.163;38566 B11136.164;39382 B11136.165;39551 B11136.166;40135 B11136.167;40430 B11136.168;40602 B11136.169;40673 B11136.170;40815 B11136.171"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09230 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-692475) 33554432, degreeTerms% "09230 1;09235 -1;18913 -1;19771 -1;20963 -1;21049 -1;26665 -1;27133 -1;31031 -1;31198 -1;26674 -1;27143 -1;31041 -1;31208 -1;35664 -1;36921 -1;38036 -1;38077 -1;34991 -1;35310 -1;35919 -1;36053 -1;39281 -1;39372 -1;40019 -1;40124 -1;39291 -1;39382 -1;40030 -1;40135 -1;40561 -1;40602 -1;40739 -1;40815 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09235 B11136.139;18913 B11136.172;19771 B11136.141;20963 B11136.173;21049 B11136.143;26665 B11136.174;27133 B11136.145;31031 B11136.175;31198 B11136.147;26674 B11136.176;27143 B11136.149;31041 B11136.177;31208 B11136.151;35664 B11136.178;36921 B11136.153;38036 B11136.179;38077 B11136.155;34991 B11136.180;35310 B11136.157;35919 B11136.181;36053 B11136.159;39281 B11136.182;39372 B11136.161;40019 B11136.183;40124 B11136.163;39291 B11136.184;39382 B11136.165;40030 B11136.185;40135 B11136.167;40561 B11136.186;40602 B11136.169;40739 B11136.187;40815 B11136.171"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09230 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2243659) 67108864, degreeTerms% "09230 1;09234 -1;19344 -1;19813 -1;20963 -1;21049 -1;26842 -1;27200 -1;31031 -1;31198 -1;26861 -1;27210 -1;31041 -1;31208 -1;36866 -1;36967 -1;38036 -1;38077 -1;35203 -1;35361 -1;35919 -1;36053 -1;39450 -1;39541 -1;40019 -1;40124 -1;39460 -1;39551 -1;40030 -1;40135 -1;40636 -1;40673 -1;40739 -1;40815 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09234 B11136.139;19344 B11136.188;19813 B11136.142;20963 B11136.173;21049 B11136.143;26842 B11136.189;27200 B11136.218;31031 B11136.175;31198 B11136.147;26861 B11136.190;27210 B11136.219;31041 B11136.177;31208 B11136.151;36866 B11136.191;36967 B11136.208;38036 B11136.179;38077 B11136.155;35203 B11136.192;35361 B11136.158;35919 B11136.181;36053 B11136.159;39450 B11136.193;39541 B11136.162;40019 B11136.183;40124 B11136.163;39460 B11136.194;39551 B11136.166;40030 B11136.185;40135 B11136.167;40636 B11136.195;40673 B11136.170;40739 B11136.187;40815 B11136.171"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09230 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-41237) 67108864, degreeTerms% "09230 1;09233 -1;22550 -1;23014 -1;26665 -1;27133 -1;26842 -1;27200 -1;31031 -1;31198 -1;28928 -1;30589 -1;35664 -1;36921 -1;36866 -1;36967 -1;38036 -1;38077 -1;38507 -1;38557 -1;39281 -1;39372 -1;39450 -1;39541 -1;40019 -1;40124 -1;40375 -1;40430 -1;40561 -1;40602 -1;40636 -1;40673 -1;40739 -1;40815 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09233 B11136.139;22550 B11136.197;23014 B11136.144;26665 B11136.174;27133 B11136.145;26842 B11136.189;27200 B11136.218;31031 B11136.175;31198 B11136.147;28928 B11136.198;30589 B11136.152;35664 B11136.178;36921 B11136.153;36866 B11136.191;36967 B11136.208;38036 B11136.179;38077 B11136.155;38507 B11136.199;38557 B11136.160;39281 B11136.182;39372 B11136.161;39450 B11136.193;39541 B11136.162;40019 B11136.183;40124 B11136.163;40375 B11136.200;40430 B11136.168;40561 B11136.186;40602 B11136.169;40636 B11136.195;40673 B11136.170;40739 B11136.187;40815 B11136.171"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09230 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-78885) 67108864, degreeTerms% "09230 1;09232 -1;22563 -1;23033 -1;26674 -1;27143 -1;26861 -1;27210 -1;31041 -1;31208 -1;28928 -1;30589 -1;35664 -1;36921 -1;36866 -1;36967 -1;38036 -1;38077 -1;38512 -1;38566 -1;39291 -1;39382 -1;39460 -1;39551 -1;40030 -1;40135 -1;40375 -1;40430 -1;40561 -1;40602 -1;40636 -1;40673 -1;40739 -1;40815 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09232 B11136.139;22563 B11136.209;23033 B11136.148;26674 B11136.176;27143 B11136.149;26861 B11136.190;27210 B11136.219;31041 B11136.177;31208 B11136.151;28928 B11136.198;30589 B11136.152;35664 B11136.178;36921 B11136.153;36866 B11136.191;36967 B11136.208;38036 B11136.179;38077 B11136.155;38512 B11136.202;38566 B11136.164;39291 B11136.184;39382 B11136.165;39460 B11136.194;39551 B11136.166;40030 B11136.185;40135 B11136.167;40375 B11136.200;40430 B11136.168;40561 B11136.186;40602 B11136.169;40636 B11136.195;40673 B11136.170;40739 B11136.187;40815 B11136.171"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09230 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3309565) 67108864, degreeTerms% "09230 1;09231 -1;34724 -1;34808 -1;34991 -1;35310 -1;35203 -1;35361 -1;35919 -1;36053 -1;38507 -1;38557 -1;39281 -1;39372 -1;39450 -1;39541 -1;40019 -1;40124 -1;38512 -1;38566 -1;39291 -1;39382 -1;39460 -1;39551 -1;40030 -1;40135 -1;40375 -1;40430 -1;40561 -1;40602 -1;40636 -1;40673 -1;40739 -1;40815 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09231 B11136.139;34724 B11136.201;34808 B11136.156;34991 B11136.180;35310 B11136.157;35203 B11136.192;35361 B11136.158;35919 B11136.181;36053 B11136.159;38507 B11136.199;38557 B11136.160;39281 B11136.182;39372 B11136.161;39450 B11136.193;39541 B11136.162;40019 B11136.183;40124 B11136.163;38512 B11136.202;38566 B11136.164;39291 B11136.184;39382 B11136.165;39460 B11136.194;39551 B11136.166;40030 B11136.185;40135 B11136.167;40375 B11136.200;40430 B11136.168;40561 B11136.186;40602 B11136.169;40636 B11136.195;40673 B11136.170;40739 B11136.187;40815 B11136.171"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03588 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2439043) 67108864, degreeTerms% "03588 1;03591 -1;09243 -1;11325 -1;11510 -1;11856 -1;13655 -1;14979 -1;15161 -1;15550 -1;13754 -1;14986 -1;15174 -1;15556 -1;15194 -1;15617 -1;15818 -1;15871 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03591 B11136.107;09243 B11136.132;11325 B11136.125;11510 B11136.110;11856 B11136.111;13655 B11136.133;14979 B11136.127;15161 B11136.114;15550 B11136.115;13754 B11136.134;14986 B11136.129;15174 B11136.118;15556 B11136.119;15194 B11136.206;15617 B11136.131;15818 B11136.222;15871 B11136.123"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03588 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (199649) 16777216, degreeTerms% "03588 1;03600 -1;08511 -1;11325 -1;11298 -1;11856 -1;11369 -1;14979 -1;14937 -1;15550 -1;11390 -1;14986 -1;14951 -1;15556 -1;11877 -1;15617 -1;15597 -1;15871 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03600 B11136.107;08511 B11136.124;11298 B11136.109;11325 B11136.125;11856 B11136.111;11369 B11136.126;14937 B11136.113;14979 B11136.127;15550 B11136.115;11390 B11136.128;14951 B11136.117;14986 B11136.129;15556 B11136.119;11877 B11136.130;15597 B11136.121;15617 B11136.131;15871 B11136.123"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03588 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (247441) 33554432, degreeTerms% "03588 1;03595 -1;09214 -1;11510 -1;11298 -1;11856 -1;13690 -1;15161 -1;14937 -1;15550 -1;13718 -1;15174 -1;14951 -1;15556 -1;15221 -1;15818 -1;15597 -1;15871 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03595 B11136.107;09214 B11136.108;11298 B11136.109;11510 B11136.110;11856 B11136.111;13690 B11136.112;14937 B11136.113;15161 B11136.114;15550 B11136.115;13718 B11136.116;14951 B11136.117;15174 B11136.118;15556 B11136.119;15221 B11136.203;15597 B11136.121;15818 B11136.222;15871 B11136.123"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03588 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-5126615) 67108864, degreeTerms% "03588 1;03590 -1;09254 -1;13655 -1;11369 -1;14979 -1;13690 -1;15161 -1;14937 -1;15550 -1;11573 -1;15194 -1;11877 -1;15617 -1;15221 -1;15818 -1;15597 -1;15871 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03590 B11136.107;09254 B11136.214;11369 B11136.126;13690 B11136.112;14937 B11136.113;13655 B11136.133;14979 B11136.127;15161 B11136.114;15550 B11136.115;11573 B11136.215;11877 B11136.130;15221 B11136.203;15597 B11136.121;15194 B11136.206;15617 B11136.131;15818 B11136.222;15871 B11136.123"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03588 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-246783) 67108864, degreeTerms% "03588 1;03589 -1;09340 -1;13754 -1;11390 -1;14986 -1;13718 -1;15174 -1;14951 -1;15556 -1;11573 -1;15194 -1;11877 -1;15617 -1;15221 -1;15818 -1;15597 -1;15871 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03589 B11136.107;09340 B11136.207;11390 B11136.128;13718 B11136.116;14951 B11136.117;13754 B11136.134;14986 B11136.129;15174 B11136.118;15556 B11136.119;11573 B11136.215;11877 B11136.130;15221 B11136.203;15597 B11136.121;15194 B11136.206;15617 B11136.131;15818 B11136.222;15871 B11136.123"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09237 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-85937) 8388608, degreeTerms% "09237 1;09243 -1;17876 -1;19772 -1;19814 -1;21050 -1;23018 -1;27135 -1;27202 -1;31199 -1;23037 -1;27145 -1;27212 -1;31209 -1;30596 -1;36925 -1;36970 -1;38079 -1;34815 -1;35318 -1;35369 -1;36062 -1;38560 -1;39376 -1;39545 -1;40129 -1;38569 -1;39386 -1;39555 -1;40140 -1;40434 -1;40606 -1;40677 -1;40816 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09243 B11136.139;17876 B11136.140;19772 B11136.141;19814 B11136.142;21050 B11136.143;23018 B11136.144;27135 B11136.145;27202 B11136.218;31199 B11136.147;23037 B11136.148;27145 B11136.149;27212 B11136.219;31209 B11136.151;30596 B11136.152;36925 B11136.153;36970 B11136.208;38079 B11136.155;34815 B11136.156;35318 B11136.157;35369 B11136.158;36062 B11136.159;38560 B11136.160;39376 B11136.161;39545 B11136.162;40129 B11136.163;38569 B11136.164;39386 B11136.165;39555 B11136.166;40140 B11136.167;40434 B11136.168;40606 B11136.169;40677 B11136.170;40816 B11136.171"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09237 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (226669) 33554432, degreeTerms% "09237 1;09242 -1;18896 -1;19772 -1;20964 -1;21050 -1;26667 -1;27135 -1;31032 -1;31199 -1;26676 -1;27145 -1;31042 -1;31209 -1;35656 -1;36925 -1;38037 -1;38079 -1;34973 -1;35318 -1;35928 -1;36062 -1;39285 -1;39376 -1;40024 -1;40129 -1;39295 -1;39386 -1;40035 -1;40140 -1;40565 -1;40606 -1;40740 -1;40816 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09242 B11136.139;18896 B11136.172;19772 B11136.141;20964 B11136.173;21050 B11136.143;26667 B11136.174;27135 B11136.145;31032 B11136.175;31199 B11136.147;26676 B11136.176;27145 B11136.149;31042 B11136.177;31209 B11136.151;35656 B11136.178;36925 B11136.153;38037 B11136.179;38079 B11136.155;34973 B11136.180;35318 B11136.157;35928 B11136.181;36062 B11136.159;39285 B11136.182;39376 B11136.161;40024 B11136.183;40129 B11136.163;39295 B11136.184;39386 B11136.165;40035 B11136.185;40140 B11136.167;40565 B11136.186;40606 B11136.169;40740 B11136.187;40816 B11136.171"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09237 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (560273) 16777216, degreeTerms% "09237 1;09241 -1;19339 -1;19814 -1;20964 -1;21050 -1;26844 -1;27202 -1;31032 -1;31199 -1;26863 -1;27212 -1;31042 -1;31209 -1;36869 -1;36970 -1;38037 -1;38079 -1;35199 -1;35369 -1;35928 -1;36062 -1;39454 -1;39545 -1;40024 -1;40129 -1;39464 -1;39555 -1;40035 -1;40140 -1;40640 -1;40677 -1;40740 -1;40816 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09241 B11136.139;19339 B11136.223;19814 B11136.142;20964 B11136.173;21050 B11136.143;26844 B11136.189;27202 B11136.218;31032 B11136.175;31199 B11136.147;26863 B11136.190;27212 B11136.219;31042 B11136.177;31209 B11136.151;36869 B11136.191;36970 B11136.208;38037 B11136.179;38079 B11136.155;35199 B11136.224;35369 B11136.158;35928 B11136.181;36062 B11136.159;39454 B11136.193;39545 B11136.162;40024 B11136.183;40129 B11136.163;39464 B11136.194;39555 B11136.166;40035 B11136.185;40140 B11136.167;40640 B11136.195;40677 B11136.170;40740 B11136.187;40816 B11136.171"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09237 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1107) 2097152, degreeTerms% "09237 1;09240 -1;22551 -1;23018 -1;26667 -1;27135 -1;26844 -1;27202 -1;31032 -1;31199 -1;28929 -1;30596 -1;35656 -1;36925 -1;36869 -1;36970 -1;38037 -1;38079 -1;38509 -1;38560 -1;39285 -1;39376 -1;39454 -1;39545 -1;40024 -1;40129 -1;40379 -1;40434 -1;40565 -1;40606 -1;40640 -1;40677 -1;40740 -1;40816 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09240 B11136.139;22551 B11136.197;23018 B11136.144;26667 B11136.174;27135 B11136.145;26844 B11136.189;27202 B11136.218;31032 B11136.175;31199 B11136.147;28929 B11136.198;30596 B11136.152;35656 B11136.178;36925 B11136.153;36869 B11136.191;36970 B11136.208;38037 B11136.179;38079 B11136.155;38509 B11136.199;38560 B11136.160;39285 B11136.182;39376 B11136.161;39454 B11136.193;39545 B11136.162;40024 B11136.183;40129 B11136.163;40379 B11136.200;40434 B11136.168;40565 B11136.186;40606 B11136.169;40640 B11136.195;40677 B11136.170;40740 B11136.187;40816 B11136.171"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09237 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-5469) 33554432, degreeTerms% "09237 1;09239 -1;22566 -1;23037 -1;26676 -1;27145 -1;26863 -1;27212 -1;31042 -1;31209 -1;28929 -1;30596 -1;35656 -1;36925 -1;36869 -1;36970 -1;38037 -1;38079 -1;38515 -1;38569 -1;39295 -1;39386 -1;39464 -1;39555 -1;40035 -1;40140 -1;40379 -1;40434 -1;40565 -1;40606 -1;40640 -1;40677 -1;40740 -1;40816 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09239 B11136.139;22566 B11136.209;23037 B11136.148;26676 B11136.176;27145 B11136.149;26863 B11136.190;27212 B11136.219;31042 B11136.177;31209 B11136.151;28929 B11136.198;30596 B11136.152;35656 B11136.178;36925 B11136.153;36869 B11136.191;36970 B11136.208;38037 B11136.179;38079 B11136.155;38515 B11136.202;38569 B11136.164;39295 B11136.184;39386 B11136.165;39464 B11136.194;39555 B11136.166;40035 B11136.185;40140 B11136.167;40379 B11136.200;40434 B11136.168;40565 B11136.186;40606 B11136.169;40640 B11136.195;40677 B11136.170;40740 B11136.187;40816 B11136.171"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11232
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11248

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09237 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (889573) 67108864, degreeTerms% "09237 1;09238 -1;34731 -1;34815 -1;34973 -1;35318 -1;35199 -1;35369 -1;35928 -1;36062 -1;38509 -1;38560 -1;39285 -1;39376 -1;39454 -1;39545 -1;40024 -1;40129 -1;38515 -1;38569 -1;39295 -1;39386 -1;39464 -1;39555 -1;40035 -1;40140 -1;40379 -1;40434 -1;40565 -1;40606 -1;40640 -1;40677 -1;40740 -1;40816 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09238 B11136.139;34731 B11136.201;34815 B11136.156;34973 B11136.180;35318 B11136.157;35199 B11136.224;35369 B11136.158;35928 B11136.181;36062 B11136.159;38509 B11136.199;38560 B11136.160;39285 B11136.182;39376 B11136.161;39454 B11136.193;39545 B11136.162;40024 B11136.183;40129 B11136.163;38515 B11136.202;38569 B11136.164;39295 B11136.184;39386 B11136.165;39464 B11136.194;39555 B11136.166;40035 B11136.185;40140 B11136.167;40379 B11136.200;40434 B11136.168;40565 B11136.186;40606 B11136.169;40640 B11136.195;40677 B11136.170;40740 B11136.187;40816 B11136.171"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03564 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-17881) 33554432, degreeTerms% "03564 1;03566 -1;09250 -1;11365 -1;11569 -1;11873 -1;13633 -1;14917 -1;15182 -1;15587 -1;13761 -1;14999 -1;15239 -1;15625 -1;15135 -1;15536 -1;15809 -1;15863 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03566 B11136.107;09250 B11136.137;11365 B11136.126;13633 B11136.112;14917 B11136.113;13761 B11136.205;14999 B11136.127;15135 B11136.114;15536 B11136.115;11569 B11136.138;11873 B11136.130;15182 B11136.203;15587 B11136.121;15239 B11136.206;15625 B11136.131;15809 B11136.222;15863 B11136.123"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03564 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-693685) 67108864, degreeTerms% "03564 1;03578 -1;08503 -1;11365 -1;11385 -1;11873 -1;11284 -1;14917 -1;14922 -1;15587 -1;11336 -1;14999 -1;15011 -1;15625 -1;11849 -1;15536 -1;15541 -1;15863 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03578 B11136.107;08503 B11136.124;11284 B11136.109;11336 B11136.125;11849 B11136.111;11365 B11136.126;14917 B11136.113;14999 B11136.127;15536 B11136.115;11385 B11136.128;14922 B11136.117;15011 B11136.129;15541 B11136.119;11873 B11136.130;15587 B11136.121;15625 B11136.131;15863 B11136.123"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03564 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (99105) 33554432, degreeTerms% "03564 1;03565 -1;09335 -1;11569 -1;11385 -1;11873 -1;13670 -1;15182 -1;14922 -1;15587 -1;13816 -1;15239 -1;15011 -1;15625 -1;15146 -1;15809 -1;15541 -1;15863 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03565 B11136.107;09335 B11136.207;11385 B11136.128;13670 B11136.116;14922 B11136.117;13816 B11136.134;15011 B11136.129;15146 B11136.118;15541 B11136.119;11569 B11136.138;11873 B11136.130;15182 B11136.203;15587 B11136.121;15239 B11136.206;15625 B11136.131;15809 B11136.222;15863 B11136.123"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03564 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (41141) 16777216, degreeTerms% "03564 1;03573 -1;09187 -1;13633 -1;11284 -1;14917 -1;13670 -1;15182 -1;14922 -1;15587 -1;11490 -1;15135 -1;11849 -1;15536 -1;15146 -1;15809 -1;15541 -1;15863 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03573 B11136.107;09187 B11136.108;11284 B11136.109;11490 B11136.110;11849 B11136.111;13633 B11136.112;14917 B11136.113;15135 B11136.114;15536 B11136.115;13670 B11136.116;14922 B11136.117;15146 B11136.118;15541 B11136.119;15182 B11136.203;15587 B11136.121;15809 B11136.222;15863 B11136.123"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03564 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-635) 67108864, degreeTerms% "03564 1;03569 -1;09314 -1;13761 -1;11336 -1;14999 -1;13816 -1;15239 -1;15011 -1;15625 -1;11490 -1;15135 -1;11849 -1;15536 -1;15146 -1;15809 -1;15541 -1;15863 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03569 B11136.107;09314 B11136.132;11336 B11136.125;11490 B11136.110;11849 B11136.111;13761 B11136.205;14999 B11136.127;15135 B11136.114;15536 B11136.115;13816 B11136.134;15011 B11136.129;15146 B11136.118;15541 B11136.119;15239 B11136.206;15625 B11136.131;15809 B11136.222;15863 B11136.123"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09244 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1085809) 67108864, degreeTerms% "09244 1;09250 -1;17877 -1;19773 -1;19818 -1;21051 -1;23015 -1;27134 -1;27205 -1;31200 -1;23038 -1;27146 -1;27217 -1;31211 -1;30590 -1;36922 -1;36971 -1;38080 -1;34816 -1;35320 -1;35373 -1;36064 -1;38561 -1;39377 -1;39548 -1;40130 -1;38571 -1;39388 -1;39559 -1;40142 -1;40435 -1;40607 -1;40680 -1;40817 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09250 B11136.139;17877 B11136.140;19773 B11136.141;19818 B11136.142;21051 B11136.143;23015 B11136.144;27134 B11136.145;27205 B11136.218;31200 B11136.147;23038 B11136.148;27146 B11136.149;27217 B11136.219;31211 B11136.151;30590 B11136.152;36922 B11136.153;36971 B11136.208;38080 B11136.155;34816 B11136.156;35320 B11136.157;35373 B11136.158;36064 B11136.159;38561 B11136.160;39377 B11136.161;39548 B11136.162;40130 B11136.163;38571 B11136.164;39388 B11136.165;39559 B11136.166;40142 B11136.167;40435 B11136.168;40607 B11136.169;40680 B11136.170;40817 B11136.171"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09244 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (540955) 67108864, degreeTerms% "09244 1;09249 -1;18902 -1;19773 -1;20965 -1;21051 -1;26666 -1;27134 -1;31033 -1;31200 -1;26677 -1;27146 -1;31045 -1;31211 -1;35644 -1;36922 -1;38038 -1;38080 -1;34985 -1;35320 -1;35930 -1;36064 -1;39286 -1;39377 -1;40025 -1;40130 -1;39297 -1;39388 -1;40037 -1;40142 -1;40566 -1;40607 -1;40741 -1;40817 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09249 B11136.139;18902 B11136.172;19773 B11136.141;20965 B11136.173;21051 B11136.143;26666 B11136.174;27134 B11136.145;31033 B11136.175;31200 B11136.147;26677 B11136.176;27146 B11136.149;31045 B11136.177;31211 B11136.151;35644 B11136.178;36922 B11136.153;38038 B11136.179;38080 B11136.155;34985 B11136.180;35320 B11136.157;35930 B11136.181;36064 B11136.159;39286 B11136.182;39377 B11136.161;40025 B11136.183;40130 B11136.163;39297 B11136.184;39388 B11136.165;40037 B11136.185;40142 B11136.167;40566 B11136.186;40607 B11136.169;40741 B11136.187;40817 B11136.171"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09244 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-188783) 67108864, degreeTerms% "09244 1;09248 -1;19348 -1;19818 -1;20965 -1;21051 -1;26847 -1;27205 -1;31033 -1;31200 -1;26868 -1;27217 -1;31045 -1;31211 -1;36871 -1;36971 -1;38038 -1;38080 -1;35212 -1;35373 -1;35930 -1;36064 -1;39457 -1;39548 -1;40025 -1;40130 -1;39468 -1;39559 -1;40037 -1;40142 -1;40643 -1;40680 -1;40741 -1;40817 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09248 B11136.139;19348 B11136.188;19818 B11136.142;20965 B11136.173;21051 B11136.143;26847 B11136.189;27205 B11136.218;31033 B11136.175;31200 B11136.147;26868 B11136.190;27217 B11136.219;31045 B11136.177;31211 B11136.151;36871 B11136.191;36971 B11136.208;38038 B11136.179;38080 B11136.155;35212 B11136.192;35373 B11136.158;35930 B11136.181;36064 B11136.159;39457 B11136.193;39548 B11136.162;40025 B11136.183;40130 B11136.163;39468 B11136.194;39559 B11136.166;40037 B11136.185;40142 B11136.167;40643 B11136.195;40680 B11136.170;40741 B11136.187;40817 B11136.171"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09244 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-329331) 67108864, degreeTerms% "09244 1;09247 -1;22548 -1;23015 -1;26666 -1;27134 -1;26847 -1;27205 -1;31033 -1;31200 -1;28920 -1;30590 -1;35644 -1;36922 -1;36871 -1;36971 -1;38038 -1;38080 -1;38495 -1;38561 -1;39286 -1;39377 -1;39457 -1;39548 -1;40025 -1;40130 -1;40380 -1;40435 -1;40566 -1;40607 -1;40643 -1;40680 -1;40741 -1;40817 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09247 B11136.139;22548 B11136.225;23015 B11136.144;26666 B11136.174;27134 B11136.145;26847 B11136.189;27205 B11136.218;31033 B11136.175;31200 B11136.147;28920 B11136.198;30590 B11136.152;35644 B11136.178;36922 B11136.153;36871 B11136.191;36971 B11136.208;38038 B11136.179;38080 B11136.155;38495 B11136.211;38561 B11136.160;39286 B11136.182;39377 B11136.161;39457 B11136.193;39548 B11136.162;40025 B11136.183;40130 B11136.163;40380 B11136.200;40435 B11136.168;40566 B11136.186;40607 B11136.169;40643 B11136.195;40680 B11136.170;40741 B11136.187;40817 B11136.171"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09244 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-470279) 67108864, degreeTerms% "09244 1;09246 -1;22567 -1;23038 -1;26677 -1;27146 -1;26868 -1;27217 -1;31045 -1;31211 -1;28920 -1;30590 -1;35644 -1;36922 -1;36871 -1;36971 -1;38038 -1;38080 -1;38516 -1;38571 -1;39297 -1;39388 -1;39468 -1;39559 -1;40037 -1;40142 -1;40380 -1;40435 -1;40566 -1;40607 -1;40643 -1;40680 -1;40741 -1;40817 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09246 B11136.139;22567 B11136.209;23038 B11136.148;26677 B11136.176;27146 B11136.149;26868 B11136.190;27217 B11136.219;31045 B11136.177;31211 B11136.151;28920 B11136.198;30590 B11136.152;35644 B11136.178;36922 B11136.153;36871 B11136.191;36971 B11136.208;38038 B11136.179;38080 B11136.155;38516 B11136.202;38571 B11136.164;39297 B11136.184;39388 B11136.165;39468 B11136.194;39559 B11136.166;40037 B11136.185;40142 B11136.167;40380 B11136.200;40435 B11136.168;40566 B11136.186;40607 B11136.169;40643 B11136.195;40680 B11136.170;40741 B11136.187;40817 B11136.171"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1789, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09244 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-611061) 67108864, degreeTerms% "09244 1;09245 -1;34732 -1;34816 -1;34985 -1;35320 -1;35212 -1;35373 -1;35930 -1;36064 -1;38495 -1;38561 -1;39286 -1;39377 -1;39457 -1;39548 -1;40025 -1;40130 -1;38516 -1;38571 -1;39297 -1;39388 -1;39468 -1;39559 -1;40037 -1;40142 -1;40380 -1;40435 -1;40566 -1;40607 -1;40643 -1;40680 -1;40741 -1;40817 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09245 B11136.139;34732 B11136.201;34816 B11136.156;34985 B11136.180;35320 B11136.157;35212 B11136.192;35373 B11136.158;35930 B11136.181;36064 B11136.159;38495 B11136.211;38561 B11136.160;39286 B11136.182;39377 B11136.161;39457 B11136.193;39548 B11136.162;40025 B11136.183;40130 B11136.163;38516 B11136.202;38571 B11136.164;39297 B11136.184;39388 B11136.165;39468 B11136.194;39559 B11136.166;40037 B11136.185;40142 B11136.167;40380 B11136.200;40435 B11136.168;40566 B11136.186;40607 B11136.169;40643 B11136.195;40680 B11136.170;40741 B11136.187;40817 B11136.171"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03585 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3218321) 67108864, degreeTerms% "03585 1;03587 -1;09257 -1;11372 -1;11576 -1;11880 -1;13654 -1;14978 -1;15196 -1;15619 -1;13692 -1;14938 -1;15225 -1;15601 -1;15160 -1;15549 -1;15817 -1;15870 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03587 B11136.107;09257 B11136.214;11372 B11136.126;13692 B11136.112;14938 B11136.113;13654 B11136.133;14978 B11136.127;15160 B11136.114;15549 B11136.115;11576 B11136.215;11880 B11136.130;15225 B11136.203;15601 B11136.121;15196 B11136.206;15619 B11136.131;15817 B11136.222;15870 B11136.123"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03585 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (309147) 67108864, degreeTerms% "03585 1;03599 -1;08510 -1;11372 -1;11392 -1;11880 -1;11323 -1;14978 -1;14983 -1;15619 -1;11297 -1;14938 -1;14950 -1;15601 -1;11855 -1;15549 -1;15554 -1;15870 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03599 B11136.107;08510 B11136.124;11297 B11136.109;11323 B11136.125;11855 B11136.111;11372 B11136.126;14938 B11136.113;14978 B11136.127;15549 B11136.115;11392 B11136.128;14950 B11136.117;14983 B11136.129;15554 B11136.119;11880 B11136.130;15601 B11136.121;15619 B11136.131;15870 B11136.123"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03585 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1199751) 67108864, degreeTerms% "03585 1;03586 -1;09342 -1;11576 -1;11392 -1;11880 -1;13750 -1;15196 -1;14983 -1;15619 -1;13717 -1;15225 -1;14950 -1;15601 -1;15170 -1;15817 -1;15554 -1;15870 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03586 B11136.107;09342 B11136.207;11392 B11136.128;13717 B11136.116;14950 B11136.117;13750 B11136.134;14983 B11136.129;15170 B11136.118;15554 B11136.119;11576 B11136.215;11880 B11136.130;15225 B11136.203;15601 B11136.121;15196 B11136.206;15619 B11136.131;15817 B11136.222;15870 B11136.123"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨495, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03585 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-6300283) 67108864, degreeTerms% "03585 1;03590 -1;09240 -1;13654 -1;11323 -1;14978 -1;13750 -1;15196 -1;14983 -1;15619 -1;11508 -1;15160 -1;11855 -1;15549 -1;15170 -1;15817 -1;15554 -1;15870 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03590 B11136.107;09240 B11136.132;11323 B11136.125;11508 B11136.110;11855 B11136.111;13654 B11136.133;14978 B11136.127;15160 B11136.114;15549 B11136.115;13750 B11136.134;14983 B11136.129;15170 B11136.118;15554 B11136.119;15196 B11136.206;15619 B11136.131;15817 B11136.222;15870 B11136.123"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00495.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows11248
end
end
