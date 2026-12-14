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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14208
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask02015
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P020
public import ENReplay.Keys.P022
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P043
public import ENReplay.Keys.P047
public import ENReplay.Keys.P051
public import ENReplay.Keys.P053
public import ENReplay.Keys.P058
public import ENReplay.Keys.P062
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part019
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511
public import ENReplay.Keys.P018
public import ENReplay.Keys.P048
public import ENReplay.Keys.P052
public import ENReplay.Keys.P059
public import ENReplay.Keys.P063
public import ENReplay.Keys.P069

@[expose] public section

/- ENReplay.Batches.Degree.B0222 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows14208

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03324 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-440951) 33554432, degreeTerms% "03324 1;03325 -1;12100 -1;13231 -2;14550 -1;13924 -2;14943 -4;15284 -2;15452 -1;15560 -2;15734 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03325 B14208.0;12100 B14208.1;13231 B14208.2;13231 B14208.3;14550 B14208.4;13924 B14208.5;14943 B14208.6;14943 B14208.7;15284 B14208.8;13924 B14208.9;14943 B14208.10;14943 B14208.11;15284 B14208.12;15452 B14208.13;15560 B14208.14;15560 B14208.15;15734 B14208.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03324 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-653737) 67108864, degreeTerms% "03324 1;03331 -1;06851 -1;13231 -1;08154 -1;14550 -1;10781 -2;14943 -2;11631 -2;15284 -2;14090 -1;15560 -1;14415 -1;15734 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03331 B14208.17;06851 B14208.18;08154 B14208.19;10781 B14208.20;11631 B14208.21;10781 B14208.22;11631 B14208.23;14090 B14208.24;14415 B14208.25;13231 B14208.2;14550 B14208.4;14943 B14208.6;15284 B14208.8;14943 B14208.10;15284 B14208.12;15560 B14208.14;15734 B14208.16"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-653737) 67108864, degreeTerms% "03324 1;03331 -1;06851 -1;13231 -1;08154 -1;14550 -1;10781 -2;14943 -2;11631 -2;15284 -2;14090 -1;15560 -1;14415 -1;15734 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03324 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (27713) 67108864, degreeTerms% "03324 1;03327 -1;08984 -1;13924 -1;10781 -2;14943 -2;11631 -1;15284 -1;13408 -1;15452 -1;14090 -2;15560 -2;14415 -1;15734 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03327 B14208.26;08984 B14208.27;10781 B14208.20;10781 B14208.28;11631 B14208.21;13408 B14208.29;14090 B14208.24;14090 B14208.30;14415 B14208.25;13924 B14208.5;14943 B14208.6;14943 B14208.7;15284 B14208.8;15452 B14208.13;15560 B14208.14;15560 B14208.15;15734 B14208.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (27713) 67108864, degreeTerms% "03324 1;03327 -1;08984 -1;13924 -1;10781 -2;14943 -2;11631 -1;15284 -1;13408 -1;15452 -1;14090 -2;15560 -2;14415 -1;15734 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12096 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-372223) 67108864, degreeTerms% "12096 1;12100 -1;21586 -1;23314 -2;30963 -1;23361 -2;31071 -4;37957 -2;31173 -1;38056 -2;43696 -1;43769 -1;43911 -2;44171 -1;43966 -2;44221 -4;44284 -2;44335 -1;44462 -2;44566 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12100 B14208.31;21586 B14208.32;23314 B14208.33;23314 B14208.34;30963 B14208.35;23361 B14208.36;31071 B14208.37;31071 B14208.38;37957 B14208.39;23361 B14208.40;31071 B14208.41;31071 B14208.42;37957 B14208.43;31173 B14208.44;38056 B14208.45;38056 B14208.46;43696 B14208.47;43769 B14208.48;43911 B14208.49;43911 B14208.50;44171 B14208.51;43966 B14208.52;44221 B14208.53;44221 B14208.54;44284 B14208.55;43966 B14208.56;44221 B14208.57;44221 B14208.58;44284 B14208.59;44335 B14208.60;44462 B14208.61;44462 B14208.62;44566 B14208.63"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12096 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-145561) 67108864, degreeTerms% "12096 1;12099 -1;22003 -1;23314 -1;25338 -1;30963 -1;28215 -2;31071 -2;35167 -2;37957 -2;37908 -1;38056 -1;43671 -1;43696 -1;32426 -1;43911 -1;35478 -1;44171 -1;40920 -2;44221 -2;41497 -2;44284 -2;44390 -1;44462 -1;44511 -1;44566 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12099 B14208.64;22003 B14208.65;23314 B14208.33;25338 B14208.66;30963 B14208.35;28215 B14208.67;31071 B14208.37;35167 B14208.68;37957 B14208.39;28215 B14208.69;31071 B14208.41;35167 B14208.70;37957 B14208.43;37908 B14208.71;38056 B14208.45;43671 B14208.72;43696 B14208.47;32426 B14208.73;43911 B14208.49;35478 B14208.74;44171 B14208.51;40920 B14208.75;44221 B14208.53;41497 B14208.76;44284 B14208.55;40920 B14208.77;44221 B14208.57;41497 B14208.78;44284 B14208.59;44390 B14208.79;44462 B14208.61;44511 B14208.80;44566 B14208.63"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-145561) 67108864, degreeTerms% "12096 1;12099 -1;22003 -1;23314 -1;25338 -1;30963 -1;28215 -2;31071 -2;35167 -2;37957 -2;37908 -1;38056 -1;43671 -1;43696 -1;32426 -1;43911 -1;35478 -1;44171 -1;40920 -2;44221 -2;41497 -2;44284 -2;44390 -1;44462 -1;44511 -1;44566 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12096 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-998513) 67108864, degreeTerms% "12096 1;12098 -1;22592 -1;23361 -1;28215 -2;31071 -2;35167 -1;37957 -1;30764 -1;31173 -1;37908 -2;38056 -2;43671 -1;43696 -1;38368 -1;43966 -1;40920 -2;44221 -2;41497 -1;44284 -1;44310 -1;44335 -1;44390 -2;44462 -2;44511 -1;44566 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12098 B14208.81;22592 B14208.82;23361 B14208.36;28215 B14208.67;31071 B14208.37;28215 B14208.83;31071 B14208.38;35167 B14208.68;37957 B14208.39;30764 B14208.84;31173 B14208.44;37908 B14208.71;38056 B14208.45;37908 B14208.85;38056 B14208.46;43671 B14208.72;43696 B14208.47;38368 B14208.86;43966 B14208.52;40920 B14208.75;44221 B14208.53;40920 B14208.87;44221 B14208.54;41497 B14208.76;44284 B14208.55;44310 B14208.88;44335 B14208.60;44390 B14208.79;44462 B14208.61;44390 B14208.89;44462 B14208.62;44511 B14208.80;44566 B14208.63"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-998513) 67108864, degreeTerms% "12096 1;12098 -1;22592 -1;23361 -1;28215 -2;31071 -2;35167 -1;37957 -1;30764 -1;31173 -1;37908 -2;38056 -2;43671 -1;43696 -1;38368 -1;43966 -1;40920 -2;44221 -2;41497 -1;44284 -1;44310 -1;44335 -1;44390 -2;44462 -2;44511 -1;44566 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12096 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-395463) 67108864, degreeTerms% "12096 1;12097 -1;30879 -1;43769 -1;32426 -2;43911 -2;35478 -1;44171 -1;38368 -2;43966 -2;40920 -4;44221 -4;41497 -2;44284 -2;44310 -1;44335 -1;44390 -2;44462 -2;44511 -1;44566 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12097 B14208.31;30879 B14208.90;43769 B14208.48;32426 B14208.73;43911 B14208.49;32426 B14208.91;43911 B14208.50;35478 B14208.74;44171 B14208.51;38368 B14208.86;43966 B14208.52;40920 B14208.75;44221 B14208.53;40920 B14208.87;44221 B14208.54;41497 B14208.76;44284 B14208.55;38368 B14208.92;43966 B14208.56;40920 B14208.77;44221 B14208.57;40920 B14208.93;44221 B14208.58;41497 B14208.78;44284 B14208.59;44310 B14208.88;44335 B14208.60;44390 B14208.79;44462 B14208.61;44390 B14208.89;44462 B14208.62;44511 B14208.80;44566 B14208.63"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03336 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1512655) 67108864, degreeTerms% "03336 1;03337 -1;12107 -1;13238 -1;13368 -1;14554 -1;13831 -1;14883 -1;15047 -1;15290 -1;14043 -1;15018 -1;15104 -1;15360 -1;15455 -1;15566 -1;15633 -1;15739 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03337 B14208.0;12107 B14208.1;13238 B14208.2;13368 B14208.3;14554 B14208.4;13831 B14208.5;14883 B14208.94;15047 B14208.7;15290 B14208.8;14043 B14208.9;15018 B14208.10;15104 B14208.11;15360 B14208.95;15455 B14208.13;15566 B14208.14;15633 B14208.15;15739 B14208.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03336 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-413781) 67108864, degreeTerms% "03336 1;03351 -1;06857 -1;13238 -1;08158 -1;14554 -1;10728 -1;14883 -1;11637 -1;15290 -1;10795 -1;15018 -1;11681 -1;15360 -1;14103 -1;15566 -1;14420 -1;15739 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03351 B14208.0;06857 B14208.18;08158 B14208.19;10728 B14208.96;11637 B14208.21;10795 B14208.22;11681 B14208.23;14103 B14208.24;14420 B14208.25;13238 B14208.2;14554 B14208.4;14883 B14208.94;15290 B14208.8;15018 B14208.10;15360 B14208.95;15566 B14208.14;15739 B14208.16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03336 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-461335) 33554432, degreeTerms% "03336 1;03346 -1;06968 -1;13368 -1;08158 -1;14554 -1;10873 -1;15047 -1;11637 -1;15290 -1;10892 -1;15104 -1;11681 -1;15360 -1;14242 -1;15633 -1;14420 -1;15739 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03346 B14208.0;06968 B14208.97;08158 B14208.19;10873 B14208.28;11637 B14208.21;10892 B14208.98;11681 B14208.23;14242 B14208.30;14420 B14208.25;13368 B14208.3;14554 B14208.4;15047 B14208.7;15290 B14208.8;15104 B14208.11;15360 B14208.95;15633 B14208.15;15739 B14208.16"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03336 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-554203) 33554432, degreeTerms% "03336 1;03342 -1;08910 -1;13831 -1;10728 -1;14883 -1;10873 -1;15047 -1;11637 -1;15290 -1;13417 -1;15455 -1;14103 -1;15566 -1;14242 -1;15633 -1;14420 -1;15739 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03342 B14208.0;08910 B14208.27;10728 B14208.96;10873 B14208.28;11637 B14208.21;13417 B14208.29;14103 B14208.24;14242 B14208.30;14420 B14208.25;13831 B14208.5;14883 B14208.94;15047 B14208.7;15290 B14208.8;15455 B14208.13;15566 B14208.14;15633 B14208.15;15739 B14208.16"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03336 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2279) 524288, degreeTerms% "03336 1;03339 -1;09050 -1;14043 -1;10795 -1;15018 -1;10892 -1;15104 -1;11681 -1;15360 -1;13417 -1;15455 -1;14103 -1;15566 -1;14242 -1;15633 -1;14420 -1;15739 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03339 B14208.0;09050 B14208.99;10795 B14208.22;10892 B14208.98;11681 B14208.23;13417 B14208.29;14103 B14208.24;14242 B14208.30;14420 B14208.25;14043 B14208.9;15018 B14208.10;15104 B14208.11;15360 B14208.95;15455 B14208.13;15566 B14208.14;15633 B14208.15;15739 B14208.16"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14208
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14224

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12101 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1924063) 67108864, degreeTerms% "12101 1;12107 -1;21587 -1;23315 -1;23324 -1;30964 -1;23352 -1;31059 -1;31085 -1;37958 -1;23368 -1;31074 -1;31094 -1;37972 -1;31174 -1;38048 -1;38061 -1;43697 -1;43770 -1;43912 -1;43917 -1;44172 -1;43959 -1;44216 -1;44225 -1;44285 -1;43970 -1;44222 -1;44227 -1;44290 -1;44336 -1;44463 -1;44468 -1;44567 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12107 B14208.31;21587 B14208.32;23315 B14208.33;23324 B14208.34;30964 B14208.35;23352 B14208.36;31059 B14208.37;31085 B14208.38;37958 B14208.39;23368 B14208.40;31074 B14208.41;31094 B14208.42;37972 B14208.43;31174 B14208.44;38048 B14208.45;38061 B14208.46;43697 B14208.47;43770 B14208.48;43912 B14208.49;43917 B14208.50;44172 B14208.51;43959 B14208.52;44216 B14208.100;44225 B14208.101;44285 B14208.55;43970 B14208.56;44222 B14208.102;44227 B14208.58;44290 B14208.59;44336 B14208.60;44463 B14208.61;44468 B14208.62;44567 B14208.63"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12101 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-767167) 67108864, degreeTerms% "12101 1;12106 -1;22004 -1;23315 -1;25347 -1;30964 -1;28190 -1;31059 -1;35169 -1;37958 -1;28220 -1;31074 -1;35183 -1;37972 -1;37897 -1;38048 -1;43672 -1;43697 -1;32427 -1;43912 -1;35479 -1;44172 -1;40911 -1;44216 -1;41500 -1;44285 -1;40933 -1;44222 -1;41530 -1;44290 -1;44391 -1;44463 -1;44512 -1;44567 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12106 B14208.31;22004 B14208.65;23315 B14208.33;25347 B14208.66;30964 B14208.35;28190 B14208.67;31059 B14208.37;35169 B14208.68;37958 B14208.39;28220 B14208.69;31074 B14208.41;35183 B14208.70;37972 B14208.43;37897 B14208.71;38048 B14208.45;43672 B14208.72;43697 B14208.47;32427 B14208.73;43912 B14208.49;35479 B14208.74;44172 B14208.51;40911 B14208.103;44216 B14208.100;41500 B14208.76;44285 B14208.55;40933 B14208.77;44222 B14208.102;41530 B14208.78;44290 B14208.59;44391 B14208.79;44463 B14208.61;44512 B14208.80;44567 B14208.63"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12101 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (22289) 67108864, degreeTerms% "12101 1;12105 -1;22024 -1;23324 -1;25347 -1;30964 -1;28235 -1;31085 -1;35169 -1;37958 -1;28255 -1;31094 -1;35183 -1;37972 -1;37918 -1;38061 -1;43672 -1;43697 -1;32459 -1;43917 -1;35479 -1;44172 -1;40938 -1;44225 -1;41500 -1;44285 -1;40948 -1;44227 -1;41530 -1;44290 -1;44396 -1;44468 -1;44512 -1;44567 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12105 B14208.31;22024 B14208.104;23324 B14208.34;25347 B14208.66;30964 B14208.35;28235 B14208.83;31085 B14208.38;35169 B14208.68;37958 B14208.39;28255 B14208.105;31094 B14208.42;35183 B14208.70;37972 B14208.43;37918 B14208.85;38061 B14208.46;43672 B14208.72;43697 B14208.47;32459 B14208.91;43917 B14208.50;35479 B14208.74;44172 B14208.51;40938 B14208.87;44225 B14208.101;41500 B14208.76;44285 B14208.55;40948 B14208.93;44227 B14208.58;41530 B14208.78;44290 B14208.59;44396 B14208.89;44468 B14208.62;44512 B14208.80;44567 B14208.63"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12101 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-260343) 33554432, degreeTerms% "12101 1;12104 -1;22578 -1;23352 -1;28190 -1;31059 -1;28235 -1;31085 -1;35169 -1;37958 -1;30765 -1;31174 -1;37897 -1;38048 -1;37918 -1;38061 -1;43672 -1;43697 -1;38353 -1;43959 -1;40911 -1;44216 -1;40938 -1;44225 -1;41500 -1;44285 -1;44311 -1;44336 -1;44391 -1;44463 -1;44396 -1;44468 -1;44512 -1;44567 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12104 B14208.31;22578 B14208.82;23352 B14208.36;28190 B14208.67;31059 B14208.37;28235 B14208.83;31085 B14208.38;35169 B14208.68;37958 B14208.39;30765 B14208.84;31174 B14208.44;37897 B14208.71;38048 B14208.45;37918 B14208.85;38061 B14208.46;43672 B14208.72;43697 B14208.47;38353 B14208.86;43959 B14208.52;40911 B14208.103;44216 B14208.100;40938 B14208.87;44225 B14208.101;41500 B14208.76;44285 B14208.55;44311 B14208.88;44336 B14208.60;44391 B14208.79;44463 B14208.61;44396 B14208.89;44468 B14208.62;44512 B14208.80;44567 B14208.63"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12101 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-190223) 16777216, degreeTerms% "12101 1;12103 -1;22610 -1;23368 -1;28220 -1;31074 -1;28255 -1;31094 -1;35183 -1;37972 -1;30765 -1;31174 -1;37897 -1;38048 -1;37918 -1;38061 -1;43672 -1;43697 -1;38393 -1;43970 -1;40933 -1;44222 -1;40948 -1;44227 -1;41530 -1;44290 -1;44311 -1;44336 -1;44391 -1;44463 -1;44396 -1;44468 -1;44512 -1;44567 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12103 B14208.31;22610 B14208.106;23368 B14208.40;28220 B14208.69;31074 B14208.41;28255 B14208.105;31094 B14208.42;35183 B14208.70;37972 B14208.43;30765 B14208.84;31174 B14208.44;37897 B14208.71;38048 B14208.45;37918 B14208.85;38061 B14208.46;43672 B14208.72;43697 B14208.47;38393 B14208.92;43970 B14208.56;40933 B14208.77;44222 B14208.102;40948 B14208.93;44227 B14208.58;41530 B14208.78;44290 B14208.59;44311 B14208.88;44336 B14208.60;44391 B14208.79;44463 B14208.61;44396 B14208.89;44468 B14208.62;44512 B14208.80;44567 B14208.63"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12101 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-69283) 2097152, degreeTerms% "12101 1;12102 -1;30880 -1;43770 -1;32427 -1;43912 -1;32459 -1;43917 -1;35479 -1;44172 -1;38353 -1;43959 -1;40911 -1;44216 -1;40938 -1;44225 -1;41500 -1;44285 -1;38393 -1;43970 -1;40933 -1;44222 -1;40948 -1;44227 -1;41530 -1;44290 -1;44311 -1;44336 -1;44391 -1;44463 -1;44396 -1;44468 -1;44512 -1;44567 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12102 B14208.31;30880 B14208.90;43770 B14208.48;32427 B14208.73;43912 B14208.49;32459 B14208.91;43917 B14208.50;35479 B14208.74;44172 B14208.51;38353 B14208.86;43959 B14208.52;40911 B14208.103;44216 B14208.100;40938 B14208.87;44225 B14208.101;41500 B14208.76;44285 B14208.55;38393 B14208.92;43970 B14208.56;40933 B14208.77;44222 B14208.102;40948 B14208.93;44227 B14208.58;41530 B14208.78;44290 B14208.59;44311 B14208.88;44336 B14208.60;44391 B14208.79;44463 B14208.61;44396 B14208.89;44468 B14208.62;44512 B14208.80;44567 B14208.63"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03357 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-271163) 33554432, degreeTerms% "03357 1;03358 -1;12113 -1;13244 -1;13374 -1;14565 -1;13886 -2;14909 -2;15059 -2;15309 -2;15459 -1;15572 -1;15640 -1;15745 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03358 B14208.0;12113 B14208.1;13244 B14208.2;13374 B14208.3;14565 B14208.4;13886 B14208.5;14909 B14208.94;15059 B14208.7;15309 B14208.8;13886 B14208.9;14909 B14208.107;15059 B14208.11;15309 B14208.12;15459 B14208.13;15572 B14208.14;15640 B14208.15;15745 B14208.16"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03357 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (6325) 4194304, degreeTerms% "03357 1;03368 -1;06864 -1;13244 -1;08164 -1;14565 -1;10740 -2;14909 -2;11643 -2;15309 -2;14110 -1;15572 -1;14426 -1;15745 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03368 B14208.0;06864 B14208.18;08164 B14208.19;10740 B14208.96;11643 B14208.21;10740 B14208.108;11643 B14208.23;14110 B14208.24;14426 B14208.25;13244 B14208.2;14565 B14208.4;14909 B14208.94;15309 B14208.8;14909 B14208.107;15309 B14208.12;15572 B14208.14;15745 B14208.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03357 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1267553) 67108864, degreeTerms% "03357 1;03364 -1;06975 -1;13374 -1;08164 -1;14565 -1;10878 -2;15059 -2;11643 -2;15309 -2;14249 -1;15640 -1;14426 -1;15745 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03364 B14208.0;06975 B14208.97;08164 B14208.19;10878 B14208.28;11643 B14208.21;10878 B14208.98;11643 B14208.23;14249 B14208.30;14426 B14208.25;13374 B14208.3;14565 B14208.4;15059 B14208.7;15309 B14208.8;15059 B14208.11;15309 B14208.12;15640 B14208.15;15745 B14208.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03357 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-148289) 67108864, degreeTerms% "03357 1;03360 -1;08944 -1;13886 -1;10740 -1;14909 -1;10878 -1;15059 -1;11643 -1;15309 -1;13421 -1;15459 -1;14110 -1;15572 -1;14249 -1;15640 -1;14426 -1;15745 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03360 B14208.26;08944 B14208.27;10740 B14208.96;10878 B14208.28;11643 B14208.21;13421 B14208.29;14110 B14208.24;14249 B14208.30;14426 B14208.25;13886 B14208.5;14909 B14208.94;15059 B14208.7;15309 B14208.8;15459 B14208.13;15572 B14208.14;15640 B14208.15;15745 B14208.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-148289) 67108864, degreeTerms% "03357 1;03360 -1;08944 -1;13886 -1;10740 -1;14909 -1;10878 -1;15059 -1;11643 -1;15309 -1;13421 -1;15459 -1;14110 -1;15572 -1;14249 -1;15640 -1;14426 -1;15745 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12108 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-566711) 67108864, degreeTerms% "12108 1;12113 -1;21588 -1;23316 -1;23325 -1;30965 -1;23357 -2;31061 -2;31088 -2;37960 -2;31177 -1;38049 -1;38063 -1;43698 -1;43771 -1;43913 -1;43918 -1;44173 -1;43963 -2;44218 -2;44226 -2;44286 -2;44337 -1;44464 -1;44469 -1;44568 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12113 B14208.31;21588 B14208.32;23316 B14208.33;23325 B14208.34;30965 B14208.35;23357 B14208.36;31061 B14208.37;31088 B14208.38;37960 B14208.39;23357 B14208.40;31061 B14208.41;31088 B14208.42;37960 B14208.43;31177 B14208.44;38049 B14208.45;38063 B14208.46;43698 B14208.47;43771 B14208.48;43913 B14208.49;43918 B14208.50;44173 B14208.51;43963 B14208.52;44218 B14208.100;44226 B14208.54;44286 B14208.55;43963 B14208.56;44218 B14208.102;44226 B14208.58;44286 B14208.59;44337 B14208.109;44464 B14208.61;44469 B14208.62;44568 B14208.63"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12108 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (218217) 33554432, degreeTerms% "12108 1;12112 -1;22005 -1;23316 -1;25348 -1;30965 -1;28193 -2;31061 -2;35171 -2;37960 -2;37898 -1;38049 -1;43673 -1;43698 -1;32428 -1;43913 -1;35480 -1;44173 -1;40915 -2;44218 -2;41503 -2;44286 -2;44392 -1;44464 -1;44513 -1;44568 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12112 B14208.31;22005 B14208.65;23316 B14208.33;25348 B14208.66;30965 B14208.35;28193 B14208.67;31061 B14208.37;35171 B14208.68;37960 B14208.39;28193 B14208.69;31061 B14208.41;35171 B14208.70;37960 B14208.43;37898 B14208.71;38049 B14208.45;43673 B14208.72;43698 B14208.47;32428 B14208.73;43913 B14208.49;35480 B14208.74;44173 B14208.51;40915 B14208.103;44218 B14208.100;41503 B14208.76;44286 B14208.55;40915 B14208.110;44218 B14208.102;41503 B14208.78;44286 B14208.59;44392 B14208.79;44464 B14208.61;44513 B14208.80;44568 B14208.63"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12108 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-950697) 67108864, degreeTerms% "12108 1;12111 -1;22025 -1;23325 -1;25348 -1;30965 -1;28240 -2;31088 -2;35171 -2;37960 -2;37920 -1;38063 -1;43673 -1;43698 -1;32460 -1;43918 -1;35480 -1;44173 -1;40940 -2;44226 -2;41503 -2;44286 -2;44397 -1;44469 -1;44513 -1;44568 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12111 B14208.31;22025 B14208.104;23325 B14208.34;25348 B14208.66;30965 B14208.35;28240 B14208.83;31088 B14208.38;35171 B14208.68;37960 B14208.39;28240 B14208.105;31088 B14208.42;35171 B14208.70;37960 B14208.43;37920 B14208.85;38063 B14208.46;43673 B14208.72;43698 B14208.47;32460 B14208.91;43918 B14208.50;35480 B14208.74;44173 B14208.51;40940 B14208.87;44226 B14208.54;41503 B14208.76;44286 B14208.55;40940 B14208.93;44226 B14208.58;41503 B14208.78;44286 B14208.59;44397 B14208.89;44469 B14208.62;44513 B14208.80;44568 B14208.63"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12108 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-529145) 67108864, degreeTerms% "12108 1;12110 -1;22586 -1;23357 -1;28193 -1;31061 -1;28240 -1;31088 -1;35171 -1;37960 -1;30768 -1;31177 -1;37898 -1;38049 -1;37920 -1;38063 -1;43673 -1;43698 -1;38361 -1;43963 -1;40915 -1;44218 -1;40940 -1;44226 -1;41503 -1;44286 -1;44312 -1;44337 -1;44392 -1;44464 -1;44397 -1;44469 -1;44513 -1;44568 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12110 B14208.81;22586 B14208.82;23357 B14208.36;28193 B14208.67;31061 B14208.37;28240 B14208.83;31088 B14208.38;35171 B14208.68;37960 B14208.39;30768 B14208.84;31177 B14208.44;37898 B14208.71;38049 B14208.45;37920 B14208.85;38063 B14208.46;43673 B14208.72;43698 B14208.47;38361 B14208.86;43963 B14208.52;40915 B14208.103;44218 B14208.100;40940 B14208.87;44226 B14208.54;41503 B14208.76;44286 B14208.55;44312 B14208.111;44337 B14208.109;44392 B14208.79;44464 B14208.61;44397 B14208.89;44469 B14208.62;44513 B14208.80;44568 B14208.63"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-529145) 67108864, degreeTerms% "12108 1;12110 -1;22586 -1;23357 -1;28193 -1;31061 -1;28240 -1;31088 -1;35171 -1;37960 -1;30768 -1;31177 -1;37898 -1;38049 -1;37920 -1;38063 -1;43673 -1;43698 -1;38361 -1;43963 -1;40915 -1;44218 -1;40940 -1;44226 -1;41503 -1;44286 -1;44312 -1;44337 -1;44392 -1;44464 -1;44397 -1;44469 -1;44513 -1;44568 -1"⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK14 H w D hD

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

end EN.Certificate.ReplayDegreeRows.Rows14224
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14240

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12108 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-927389) 16777216, degreeTerms% "12108 1;12109 -1;30881 -1;43771 -1;32428 -1;43913 -1;32460 -1;43918 -1;35480 -1;44173 -1;38361 -2;43963 -2;40915 -2;44218 -2;40940 -2;44226 -2;41503 -2;44286 -2;44312 -1;44337 -1;44392 -1;44464 -1;44397 -1;44469 -1;44513 -1;44568 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12109 B14208.31;30881 B14208.90;43771 B14208.48;32428 B14208.73;43913 B14208.49;32460 B14208.91;43918 B14208.50;35480 B14208.74;44173 B14208.51;38361 B14208.86;43963 B14208.52;40915 B14208.103;44218 B14208.100;40940 B14208.87;44226 B14208.54;41503 B14208.76;44286 B14208.55;38361 B14208.92;43963 B14208.56;40915 B14208.110;44218 B14208.102;40940 B14208.93;44226 B14208.58;41503 B14208.78;44286 B14208.59;44312 B14208.111;44337 B14208.109;44392 B14208.79;44464 B14208.61;44397 B14208.89;44469 B14208.62;44513 B14208.80;44568 B14208.63"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03394 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1078503) 67108864, degreeTerms% "03394 1;03395 -1;12119 -1;13272 -2;14570 -1;13837 -1;14916 -2;15316 -1;14049 -1;15035 -2;15372 -1;15461 -1;15583 -2;15756 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03395 B14208.0;12119 B14208.1;13272 B14208.2;13272 B14208.3;14570 B14208.4;13837 B14208.5;14916 B14208.94;14916 B14208.112;15316 B14208.8;14049 B14208.9;15035 B14208.10;15035 B14208.11;15372 B14208.95;15461 B14208.113;15583 B14208.14;15583 B14208.15;15756 B14208.16"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03394 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1078543) 67108864, degreeTerms% "03394 1;03404 -1;06884 -1;13272 -1;08176 -1;14570 -1;10761 -1;14916 -1;11656 -1;15316 -1;10812 -1;15035 -1;11701 -1;15372 -1;14130 -1;15583 -1;14438 -1;15756 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03404 B14208.17;06884 B14208.18;08176 B14208.19;10761 B14208.96;11656 B14208.21;10812 B14208.22;11701 B14208.23;14130 B14208.24;14438 B14208.25;13272 B14208.2;14570 B14208.4;14916 B14208.94;15316 B14208.8;15035 B14208.10;15372 B14208.95;15583 B14208.14;15756 B14208.16"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1078543) 67108864, degreeTerms% "03394 1;03404 -1;06884 -1;13272 -1;08176 -1;14570 -1;10761 -1;14916 -1;11656 -1;15316 -1;10812 -1;15035 -1;11701 -1;15372 -1;14130 -1;15583 -1;14438 -1;15756 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03394 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1505261) 67108864, degreeTerms% "03394 1;03400 -1;08917 -1;13837 -1;10761 -2;14916 -2;11656 -1;15316 -1;13422 -1;15461 -1;14130 -2;15583 -2;14438 -1;15756 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03400 B14208.0;08917 B14208.27;10761 B14208.96;10761 B14208.114;11656 B14208.21;13422 B14208.115;14130 B14208.24;14130 B14208.30;14438 B14208.25;13837 B14208.5;14916 B14208.94;14916 B14208.112;15316 B14208.8;15461 B14208.113;15583 B14208.14;15583 B14208.15;15756 B14208.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03394 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-786001) 67108864, degreeTerms% "03394 1;03397 -1;09064 -1;14049 -1;10812 -2;15035 -2;11701 -1;15372 -1;13422 -1;15461 -1;14130 -2;15583 -2;14438 -1;15756 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03397 B14208.0;09064 B14208.99;10812 B14208.22;10812 B14208.98;11701 B14208.23;13422 B14208.115;14130 B14208.24;14130 B14208.30;14438 B14208.25;14049 B14208.9;15035 B14208.10;15035 B14208.11;15372 B14208.95;15461 B14208.113;15583 B14208.14;15583 B14208.15;15756 B14208.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12114 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2418433) 67108864, degreeTerms% "12114 1;12119 -1;21589 -1;23318 -2;30967 -1;23353 -1;31063 -2;37961 -1;23369 -1;31079 -2;37973 -1;31175 -1;38052 -2;43699 -1;43772 -1;43914 -2;44174 -1;43960 -1;44219 -2;44287 -1;43971 -1;44224 -2;44291 -1;44337 -1;44465 -2;44569 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12119 B14208.31;21589 B14208.32;23318 B14208.33;23318 B14208.34;30967 B14208.35;23353 B14208.36;31063 B14208.37;31063 B14208.38;37961 B14208.39;23369 B14208.40;31079 B14208.41;31079 B14208.42;37973 B14208.43;31175 B14208.44;38052 B14208.45;38052 B14208.46;43699 B14208.47;43772 B14208.48;43914 B14208.49;43914 B14208.50;44174 B14208.51;43960 B14208.52;44219 B14208.100;44219 B14208.101;44287 B14208.55;43971 B14208.56;44224 B14208.57;44224 B14208.58;44291 B14208.59;44337 B14208.60;44465 B14208.61;44465 B14208.62;44569 B14208.63"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12114 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-173301) 33554432, degreeTerms% "12114 1;12118 -1;22009 -1;23318 -1;25350 -1;30967 -1;28195 -1;31063 -1;35172 -1;37961 -1;28227 -1;31079 -1;35185 -1;37973 -1;37902 -1;38052 -1;43674 -1;43699 -1;32433 -1;43914 -1;35482 -1;44174 -1;40916 -1;44219 -1;41504 -1;44287 -1;40936 -1;44224 -1;41531 -1;44291 -1;44393 -1;44465 -1;44514 -1;44569 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12118 B14208.64;22009 B14208.65;23318 B14208.33;25350 B14208.66;30967 B14208.35;28195 B14208.67;31063 B14208.37;35172 B14208.68;37961 B14208.39;28227 B14208.69;31079 B14208.41;35185 B14208.70;37973 B14208.43;37902 B14208.71;38052 B14208.45;43674 B14208.72;43699 B14208.47;32433 B14208.73;43914 B14208.49;35482 B14208.74;44174 B14208.51;40916 B14208.103;44219 B14208.100;41504 B14208.76;44287 B14208.55;40936 B14208.77;44224 B14208.57;41531 B14208.78;44291 B14208.59;44393 B14208.79;44465 B14208.61;44514 B14208.80;44569 B14208.63"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-173301) 33554432, degreeTerms% "12114 1;12118 -1;22009 -1;23318 -1;25350 -1;30967 -1;28195 -1;31063 -1;35172 -1;37961 -1;28227 -1;31079 -1;35185 -1;37973 -1;37902 -1;38052 -1;43674 -1;43699 -1;32433 -1;43914 -1;35482 -1;44174 -1;40916 -1;44219 -1;41504 -1;44287 -1;40936 -1;44224 -1;41531 -1;44291 -1;44393 -1;44465 -1;44514 -1;44569 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12114 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1319193) 67108864, degreeTerms% "12114 1;12117 -1;22579 -1;23353 -1;28195 -2;31063 -2;35172 -1;37961 -1;30766 -1;31175 -1;37902 -2;38052 -2;43674 -1;43699 -1;38354 -1;43960 -1;40916 -2;44219 -2;41504 -1;44287 -1;44312 -1;44337 -1;44393 -2;44465 -2;44514 -1;44569 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12117 B14208.31;22579 B14208.82;23353 B14208.36;28195 B14208.67;31063 B14208.37;28195 B14208.83;31063 B14208.38;35172 B14208.68;37961 B14208.39;30766 B14208.84;31175 B14208.44;37902 B14208.71;38052 B14208.45;37902 B14208.85;38052 B14208.46;43674 B14208.72;43699 B14208.47;38354 B14208.86;43960 B14208.52;40916 B14208.103;44219 B14208.100;40916 B14208.116;44219 B14208.101;41504 B14208.76;44287 B14208.55;44312 B14208.88;44337 B14208.60;44393 B14208.79;44465 B14208.61;44393 B14208.89;44465 B14208.62;44514 B14208.80;44569 B14208.63"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12114 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (477971) 67108864, degreeTerms% "12114 1;12116 -1;22611 -1;23369 -1;28227 -2;31079 -2;35185 -1;37973 -1;30766 -1;31175 -1;37902 -2;38052 -2;43674 -1;43699 -1;38394 -1;43971 -1;40936 -2;44224 -2;41531 -1;44291 -1;44312 -1;44337 -1;44393 -2;44465 -2;44514 -1;44569 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12116 B14208.31;22611 B14208.106;23369 B14208.40;28227 B14208.69;31079 B14208.41;28227 B14208.105;31079 B14208.42;35185 B14208.70;37973 B14208.43;30766 B14208.84;31175 B14208.44;37902 B14208.71;38052 B14208.45;37902 B14208.85;38052 B14208.46;43674 B14208.72;43699 B14208.47;38394 B14208.92;43971 B14208.56;40936 B14208.77;44224 B14208.57;40936 B14208.93;44224 B14208.58;41531 B14208.78;44291 B14208.59;44312 B14208.88;44337 B14208.60;44393 B14208.79;44465 B14208.61;44393 B14208.89;44465 B14208.62;44514 B14208.80;44569 B14208.63"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12114 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-410115) 33554432, degreeTerms% "12114 1;12115 -1;30883 -1;43772 -1;32433 -2;43914 -2;35482 -1;44174 -1;38354 -1;43960 -1;40916 -2;44219 -2;41504 -1;44287 -1;38394 -1;43971 -1;40936 -2;44224 -2;41531 -1;44291 -1;44312 -1;44337 -1;44393 -2;44465 -2;44514 -1;44569 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12115 B14208.31;30883 B14208.90;43772 B14208.48;32433 B14208.73;43914 B14208.49;32433 B14208.91;43914 B14208.50;35482 B14208.74;44174 B14208.51;38354 B14208.86;43960 B14208.52;40916 B14208.103;44219 B14208.100;40916 B14208.116;44219 B14208.101;41504 B14208.76;44287 B14208.55;38394 B14208.92;43971 B14208.56;40936 B14208.77;44224 B14208.57;40936 B14208.93;44224 B14208.58;41531 B14208.78;44291 B14208.59;44312 B14208.88;44337 B14208.60;44393 B14208.79;44465 B14208.61;44393 B14208.89;44465 B14208.62;44514 B14208.80;44569 B14208.63"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03410 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1691017) 33554432, degreeTerms% "03410 1;03411 -1;12124 -1;13279 -2;14579 -1;13893 -2;14944 -2;15023 -2;15333 -2;15472 -1;15590 -2;15762 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03411 B14208.0;12124 B14208.1;13279 B14208.2;13279 B14208.117;14579 B14208.4;13893 B14208.5;14944 B14208.94;15023 B14208.7;15333 B14208.8;13893 B14208.118;15023 B14208.10;14944 B14208.119;15333 B14208.120;15472 B14208.13;15590 B14208.14;15590 B14208.121;15762 B14208.16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03410 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (205139) 67108864, degreeTerms% "03410 1;03417 -1;06891 -1;13279 -1;08181 -1;14579 -1;10782 -1;14944 -1;11661 -2;15333 -2;10807 -1;15023 -1;14137 -1;15590 -1;14443 -1;15762 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03417 B14208.122;06891 B14208.18;08181 B14208.19;10782 B14208.96;11661 B14208.21;10807 B14208.22;11661 B14208.123;14137 B14208.24;14443 B14208.25;13279 B14208.2;14579 B14208.4;14944 B14208.94;15333 B14208.8;15023 B14208.10;15333 B14208.120;15590 B14208.14;15762 B14208.16"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03410 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (205139) 67108864, degreeTerms% "03410 1;03417 -1;06891 -1;13279 -1;08181 -1;14579 -1;10807 -1;15023 -1;11661 -2;15333 -2;10782 -1;14944 -1;14137 -1;15590 -1;14443 -1;15762 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03417 B14208.122;06891 B14208.18;08181 B14208.19;10782 B14208.96;11661 B14208.21;10807 B14208.22;11661 B14208.123;14137 B14208.24;14443 B14208.25;13279 B14208.2;14579 B14208.4;14944 B14208.94;15333 B14208.8;15023 B14208.10;15333 B14208.120;15590 B14208.14;15762 B14208.16"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03410 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-758657) 67108864, degreeTerms% "03410 1;03413 -1;08958 -1;13893 -1;10782 -1;14944 -1;10807 -1;15023 -1;11661 -1;15333 -1;13434 -1;15472 -1;14137 -2;15590 -2;14443 -1;15762 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03413 B14208.122;08958 B14208.27;10782 B14208.96;10807 B14208.28;11661 B14208.21;13434 B14208.29;14137 B14208.24;14137 B14208.124;14443 B14208.25;13893 B14208.5;14944 B14208.94;15023 B14208.7;15333 B14208.8;15472 B14208.13;15590 B14208.14;15590 B14208.121;15762 B14208.16"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14240
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14256

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03410 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-758657) 67108864, degreeTerms% "03410 1;03413 -1;08958 -1;13893 -1;10807 -1;15023 -1;10782 -1;14944 -1;11661 -1;15333 -1;13434 -1;15472 -1;14137 -2;15590 -2;14443 -1;15762 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03413 B14208.122;08958 B14208.27;10782 B14208.96;10807 B14208.28;11661 B14208.21;13434 B14208.29;14137 B14208.24;14137 B14208.124;14443 B14208.25;13893 B14208.5;14944 B14208.94;15023 B14208.7;15333 B14208.8;15472 B14208.13;15590 B14208.14;15590 B14208.121;15762 B14208.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12120 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2667963) 67108864, degreeTerms% "12120 1;12124 -1;21590 -1;23319 -2;30968 -1;23358 -2;31066 -2;31076 -2;37963 -2;31178 -1;38053 -2;43700 -1;43773 -1;43915 -2;44175 -1;43964 -2;44221 -2;44223 -2;44288 -2;44338 -1;44466 -2;44570 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12124 B14208.31;21590 B14208.32;23319 B14208.33;23319 B14208.125;30968 B14208.35;23358 B14208.36;31066 B14208.37;31076 B14208.38;37963 B14208.39;23358 B14208.126;31076 B14208.41;31066 B14208.42;37963 B14208.127;31178 B14208.44;38053 B14208.45;38053 B14208.128;43700 B14208.47;43773 B14208.48;43915 B14208.49;43915 B14208.129;44175 B14208.51;43964 B14208.52;44221 B14208.100;44223 B14208.101;44288 B14208.55;43964 B14208.130;44223 B14208.102;44221 B14208.131;44288 B14208.132;44338 B14208.60;44466 B14208.61;44466 B14208.133;44570 B14208.63"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12120 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1354597) 33554432, degreeTerms% "12120 1;12123 -1;22010 -1;23319 -1;25351 -1;30968 -1;28200 -1;31066 -1;35174 -2;37963 -2;28222 -1;31076 -1;37904 -1;38053 -1;43675 -1;43700 -1;32434 -1;43915 -1;35483 -1;44175 -1;40920 -1;44221 -1;41507 -2;44288 -2;40934 -1;44223 -1;44394 -1;44466 -1;44515 -1;44570 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12123 B14208.134;22010 B14208.65;23319 B14208.33;25351 B14208.66;30968 B14208.35;28200 B14208.67;31066 B14208.37;35174 B14208.68;37963 B14208.39;28222 B14208.69;31076 B14208.41;35174 B14208.135;37963 B14208.127;37904 B14208.71;38053 B14208.45;43675 B14208.72;43700 B14208.47;32434 B14208.73;43915 B14208.49;35483 B14208.74;44175 B14208.51;40920 B14208.103;44221 B14208.100;41507 B14208.76;44288 B14208.55;40934 B14208.77;44223 B14208.102;41507 B14208.136;44288 B14208.132;44394 B14208.79;44466 B14208.61;44515 B14208.80;44570 B14208.63"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12120 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1354597) 33554432, degreeTerms% "12120 1;12123 -1;22010 -1;23319 -1;25351 -1;30968 -1;28222 -1;31076 -1;35174 -2;37963 -2;28200 -1;31066 -1;37904 -1;38053 -1;43675 -1;43700 -1;32434 -1;43915 -1;35483 -1;44175 -1;40934 -1;44223 -1;41507 -2;44288 -2;40920 -1;44221 -1;44394 -1;44466 -1;44515 -1;44570 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12123 B14208.134;22010 B14208.65;23319 B14208.33;25351 B14208.66;30968 B14208.35;28200 B14208.67;31066 B14208.37;35174 B14208.68;37963 B14208.39;28222 B14208.69;31076 B14208.41;35174 B14208.135;37963 B14208.127;37904 B14208.71;38053 B14208.45;43675 B14208.72;43700 B14208.47;32434 B14208.73;43915 B14208.49;35483 B14208.74;44175 B14208.51;40920 B14208.103;44221 B14208.100;41507 B14208.76;44288 B14208.55;40934 B14208.77;44223 B14208.102;41507 B14208.136;44288 B14208.132;44394 B14208.79;44466 B14208.61;44515 B14208.80;44570 B14208.63"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12120 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-175449) 2097152, degreeTerms% "12120 1;12122 -1;22587 -1;23358 -1;28200 -1;31066 -1;28222 -1;31076 -1;35174 -1;37963 -1;30769 -1;31178 -1;37904 -2;38053 -2;43675 -1;43700 -1;38363 -1;43964 -1;40920 -1;44221 -1;40934 -1;44223 -1;41507 -1;44288 -1;44313 -1;44338 -1;44394 -2;44466 -2;44515 -1;44570 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12122 B14208.134;22587 B14208.82;23358 B14208.36;28200 B14208.67;31066 B14208.37;28222 B14208.83;31076 B14208.38;35174 B14208.68;37963 B14208.39;30769 B14208.84;31178 B14208.44;37904 B14208.71;38053 B14208.45;37904 B14208.137;38053 B14208.128;43675 B14208.72;43700 B14208.47;38363 B14208.86;43964 B14208.52;40920 B14208.103;44221 B14208.100;40934 B14208.87;44223 B14208.101;41507 B14208.76;44288 B14208.55;44313 B14208.88;44338 B14208.60;44394 B14208.79;44466 B14208.61;44394 B14208.138;44466 B14208.133;44515 B14208.80;44570 B14208.63"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12120 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-175449) 2097152, degreeTerms% "12120 1;12122 -1;22587 -1;23358 -1;28222 -1;31076 -1;28200 -1;31066 -1;35174 -1;37963 -1;30769 -1;31178 -1;37904 -2;38053 -2;43675 -1;43700 -1;38363 -1;43964 -1;40934 -1;44223 -1;40920 -1;44221 -1;41507 -1;44288 -1;44313 -1;44338 -1;44394 -2;44466 -2;44515 -1;44570 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12122 B14208.134;22587 B14208.82;23358 B14208.36;28200 B14208.67;31066 B14208.37;28222 B14208.83;31076 B14208.38;35174 B14208.68;37963 B14208.39;30769 B14208.84;31178 B14208.44;37904 B14208.71;38053 B14208.45;37904 B14208.137;38053 B14208.128;43675 B14208.72;43700 B14208.47;38363 B14208.86;43964 B14208.52;40920 B14208.103;44221 B14208.100;40934 B14208.87;44223 B14208.101;41507 B14208.76;44288 B14208.55;44313 B14208.88;44338 B14208.60;44394 B14208.79;44466 B14208.61;44394 B14208.138;44466 B14208.133;44515 B14208.80;44570 B14208.63"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12120 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1082009) 4194304, degreeTerms% "12120 1;12121 -1;30884 -1;43773 -1;32434 -2;43915 -2;35483 -1;44175 -1;38363 -2;43964 -2;40920 -2;44221 -2;40934 -2;44223 -2;41507 -2;44288 -2;44313 -1;44338 -1;44394 -2;44466 -2;44515 -1;44570 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12121 B14208.31;30884 B14208.90;43773 B14208.48;32434 B14208.73;43915 B14208.49;32434 B14208.139;43915 B14208.129;35483 B14208.74;44175 B14208.51;38363 B14208.86;43964 B14208.52;40920 B14208.103;44221 B14208.100;40934 B14208.87;44223 B14208.101;41507 B14208.76;44288 B14208.55;38363 B14208.140;43964 B14208.130;40934 B14208.77;44223 B14208.102;40920 B14208.141;44221 B14208.131;41507 B14208.136;44288 B14208.132;44313 B14208.88;44338 B14208.60;44394 B14208.79;44466 B14208.61;44394 B14208.138;44466 B14208.133;44515 B14208.80;44570 B14208.63"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03444 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-172871) 16777216, degreeTerms% "03444 1;03445 -1;12131 -1;13286 -1;13381 -1;14583 -1;13844 -1;14930 -1;15060 -1;15347 -1;13931 -1;15036 -1;15111 -1;15396 -1;15431 -1;15604 -1;15671 -1;15774 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03445 B14208.0;12131 B14208.1;13286 B14208.2;13381 B14208.3;14583 B14208.4;13844 B14208.5;14930 B14208.94;15060 B14208.112;15347 B14208.8;13931 B14208.9;15036 B14208.107;15111 B14208.11;15396 B14208.95;15431 B14208.113;15604 B14208.14;15671 B14208.15;15774 B14208.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03444 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-88117) 8388608, degreeTerms% "03444 1;03459 -1;06905 -1;13286 -1;08192 -1;14583 -1;10768 -1;14930 -1;11674 -1;15347 -1;10813 -1;15036 -1;11719 -1;15396 -1;14151 -1;15604 -1;14454 -1;15774 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03459 B14208.0;06905 B14208.18;08192 B14208.19;10768 B14208.96;11674 B14208.21;10813 B14208.108;11719 B14208.23;14151 B14208.24;14454 B14208.25;13286 B14208.2;14583 B14208.4;14930 B14208.94;15347 B14208.8;15036 B14208.107;15396 B14208.95;15604 B14208.14;15774 B14208.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03444 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-271393) 8388608, degreeTerms% "03444 1;03454 -1;06988 -1;13381 -1;08192 -1;14583 -1;10879 -1;15060 -1;11674 -1;15347 -1;10906 -1;15111 -1;11719 -1;15396 -1;14262 -1;15671 -1;14454 -1;15774 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03454 B14208.0;06988 B14208.97;08192 B14208.19;10879 B14208.114;11674 B14208.21;10906 B14208.98;11719 B14208.23;14262 B14208.30;14454 B14208.25;13381 B14208.3;14583 B14208.4;15060 B14208.112;15347 B14208.8;15111 B14208.11;15396 B14208.95;15671 B14208.15;15774 B14208.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03444 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-542063) 16777216, degreeTerms% "03444 1;03450 -1;08923 -1;13844 -1;10768 -1;14930 -1;10879 -1;15060 -1;11674 -1;15347 -1;13396 -1;15431 -1;14151 -1;15604 -1;14262 -1;15671 -1;14454 -1;15774 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03450 B14208.0;08923 B14208.27;10768 B14208.96;10879 B14208.114;11674 B14208.21;13396 B14208.115;14151 B14208.24;14262 B14208.30;14454 B14208.25;13844 B14208.5;14930 B14208.94;15060 B14208.112;15347 B14208.8;15431 B14208.113;15604 B14208.14;15671 B14208.15;15774 B14208.16"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (0, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03444 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-569861) 67108864, degreeTerms% "03444 1;03447 -1;08990 -1;13931 -1;10813 -1;15036 -1;10906 -1;15111 -1;11719 -1;15396 -1;13396 -1;15431 -1;14151 -1;15604 -1;14262 -1;15671 -1;14454 -1;15774 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03447 B14208.0;08990 B14208.99;10813 B14208.108;10906 B14208.98;11719 B14208.23;13396 B14208.115;14151 B14208.24;14262 B14208.30;14454 B14208.25;13931 B14208.9;15036 B14208.107;15111 B14208.11;15396 B14208.95;15431 B14208.113;15604 B14208.14;15671 B14208.15;15774 B14208.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12125 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-972665) 67108864, degreeTerms% "12125 1;12131 -1;21591 -1;23320 -1;23326 -1;30970 -1;23354 -1;31064 -1;31086 -1;37965 -1;23362 -1;31077 -1;31091 -1;37975 -1;31171 -1;38051 -1;38060 -1;43701 -1;43774 -1;43916 -1;43919 -1;44176 -1;43961 -1;44220 -1;44226 -1;44289 -1;43967 -1;44224 -1;44228 -1;44292 -1;44334 -1;44467 -1;44470 -1;44571 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12131 B14208.31;21591 B14208.32;23320 B14208.33;23326 B14208.34;30970 B14208.35;23354 B14208.36;31064 B14208.37;31086 B14208.38;37965 B14208.39;23362 B14208.40;31077 B14208.41;31091 B14208.42;37975 B14208.43;31171 B14208.44;38051 B14208.45;38060 B14208.46;43701 B14208.47;43774 B14208.48;43916 B14208.49;43919 B14208.50;44176 B14208.51;43961 B14208.52;44220 B14208.100;44226 B14208.101;44289 B14208.55;43967 B14208.56;44224 B14208.102;44228 B14208.131;44292 B14208.59;44334 B14208.60;44467 B14208.61;44470 B14208.62;44571 B14208.63"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12125 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-643183) 33554432, degreeTerms% "12125 1;12130 -1;22011 -1;23320 -1;25354 -1;30970 -1;28196 -1;31064 -1;35175 -1;37965 -1;28223 -1;31077 -1;35187 -1;37975 -1;37901 -1;38051 -1;43676 -1;43701 -1;32436 -1;43916 -1;35486 -1;44176 -1;40918 -1;44220 -1;41509 -1;44289 -1;40936 -1;44224 -1;41533 -1;44292 -1;44395 -1;44467 -1;44516 -1;44571 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12130 B14208.31;22011 B14208.65;23320 B14208.33;25354 B14208.66;30970 B14208.35;28196 B14208.67;31064 B14208.37;35175 B14208.68;37965 B14208.39;28223 B14208.69;31077 B14208.41;35187 B14208.70;37975 B14208.43;37901 B14208.71;38051 B14208.45;43676 B14208.72;43701 B14208.47;32436 B14208.73;43916 B14208.49;35486 B14208.74;44176 B14208.51;40918 B14208.103;44220 B14208.100;41509 B14208.76;44289 B14208.55;40936 B14208.110;44224 B14208.102;41533 B14208.78;44292 B14208.59;44395 B14208.79;44467 B14208.61;44516 B14208.80;44571 B14208.63"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12125 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1811423) 67108864, degreeTerms% "12125 1;12129 -1;22026 -1;23326 -1;25354 -1;30970 -1;28236 -1;31086 -1;35175 -1;37965 -1;28245 -1;31091 -1;35187 -1;37975 -1;37916 -1;38060 -1;43676 -1;43701 -1;32462 -1;43919 -1;35486 -1;44176 -1;40940 -1;44226 -1;41509 -1;44289 -1;40949 -1;44228 -1;41533 -1;44292 -1;44398 -1;44470 -1;44516 -1;44571 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12129 B14208.31;22026 B14208.104;23326 B14208.34;25354 B14208.66;30970 B14208.35;28236 B14208.83;31086 B14208.38;35175 B14208.68;37965 B14208.39;28245 B14208.105;31091 B14208.42;35187 B14208.70;37975 B14208.43;37916 B14208.85;38060 B14208.46;43676 B14208.72;43701 B14208.47;32462 B14208.91;43919 B14208.50;35486 B14208.74;44176 B14208.51;40940 B14208.116;44226 B14208.101;41509 B14208.76;44289 B14208.55;40949 B14208.93;44228 B14208.131;41533 B14208.78;44292 B14208.59;44398 B14208.89;44470 B14208.62;44516 B14208.80;44571 B14208.63"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12125 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1172313) 67108864, degreeTerms% "12125 1;12128 -1;22580 -1;23354 -1;28196 -1;31064 -1;28236 -1;31086 -1;35175 -1;37965 -1;30762 -1;31171 -1;37901 -1;38051 -1;37916 -1;38060 -1;43676 -1;43701 -1;38355 -1;43961 -1;40918 -1;44220 -1;40940 -1;44226 -1;41509 -1;44289 -1;44309 -1;44334 -1;44395 -1;44467 -1;44398 -1;44470 -1;44516 -1;44571 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12128 B14208.31;22580 B14208.82;23354 B14208.36;28196 B14208.67;31064 B14208.37;28236 B14208.83;31086 B14208.38;35175 B14208.68;37965 B14208.39;30762 B14208.84;31171 B14208.44;37901 B14208.71;38051 B14208.45;37916 B14208.85;38060 B14208.46;43676 B14208.72;43701 B14208.47;38355 B14208.86;43961 B14208.52;40918 B14208.103;44220 B14208.100;40940 B14208.116;44226 B14208.101;41509 B14208.76;44289 B14208.55;44309 B14208.88;44334 B14208.60;44395 B14208.79;44467 B14208.61;44398 B14208.89;44470 B14208.62;44516 B14208.80;44571 B14208.63"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14256
end
end

/- ENReplay.Batches.Degree.B0223 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows14272

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12125 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-601049) 33554432, degreeTerms% "12125 1;12127 -1;22593 -1;23362 -1;28223 -1;31077 -1;28245 -1;31091 -1;35187 -1;37975 -1;30762 -1;31171 -1;37901 -1;38051 -1;37916 -1;38060 -1;43676 -1;43701 -1;38370 -1;43967 -1;40936 -1;44224 -1;40949 -1;44228 -1;41533 -1;44292 -1;44309 -1;44334 -1;44395 -1;44467 -1;44398 -1;44470 -1;44516 -1;44571 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12127 B14208.31;22593 B14208.106;23362 B14208.40;28223 B14208.69;31077 B14208.41;28245 B14208.105;31091 B14208.42;35187 B14208.70;37975 B14208.43;30762 B14208.84;31171 B14208.44;37901 B14208.71;38051 B14208.45;37916 B14208.85;38060 B14208.46;43676 B14208.72;43701 B14208.47;38370 B14208.92;43967 B14208.56;40936 B14208.110;44224 B14208.102;40949 B14208.93;44228 B14208.131;41533 B14208.78;44292 B14208.59;44309 B14208.88;44334 B14208.60;44395 B14208.79;44467 B14208.61;44398 B14208.89;44470 B14208.62;44516 B14208.80;44571 B14208.63"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (1, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12125 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-777935) 33554432, degreeTerms% "12125 1;12126 -1;30886 -1;43774 -1;32436 -1;43916 -1;32462 -1;43919 -1;35486 -1;44176 -1;38355 -1;43961 -1;40918 -1;44220 -1;40940 -1;44226 -1;41509 -1;44289 -1;38370 -1;43967 -1;40936 -1;44224 -1;40949 -1;44228 -1;41533 -1;44292 -1;44309 -1;44334 -1;44395 -1;44467 -1;44398 -1;44470 -1;44516 -1;44571 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12126 B14208.31;30886 B14208.90;43774 B14208.48;32436 B14208.73;43916 B14208.49;32462 B14208.91;43919 B14208.50;35486 B14208.74;44176 B14208.51;38355 B14208.86;43961 B14208.52;40918 B14208.103;44220 B14208.100;40940 B14208.116;44226 B14208.101;41509 B14208.76;44289 B14208.55;38370 B14208.92;43967 B14208.56;40936 B14208.110;44224 B14208.102;40949 B14208.93;44228 B14208.131;41533 B14208.78;44292 B14208.59;44309 B14208.88;44334 B14208.60;44395 B14208.79;44467 B14208.61;44398 B14208.89;44470 B14208.62;44516 B14208.80;44571 B14208.63"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03509 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-436715) 16777216, degreeTerms% "03509 1;03510 -1;12136 -1;13387 -2;14595 -1;13899 -2;15105 -4;15414 -2;15425 -1;15695 -2;15795 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03510 B14208.0;12136 B14208.1;13387 B14208.2;13387 B14208.3;14595 B14208.4;13899 B14208.5;15105 B14208.94;15105 B14208.112;15414 B14208.8;13899 B14208.9;15105 B14208.107;15105 B14208.119;15414 B14208.12;15425 B14208.113;15695 B14208.14;15695 B14208.15;15795 B14208.16"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03509 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-653669) 67108864, degreeTerms% "03509 1;03516 -1;07007 -1;13387 -1;08224 -1;14595 -1;10893 -2;15105 -2;11751 -2;15414 -2;14302 -1;15695 -1;14482 -1;15795 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03516 B14208.17;07007 B14208.18;08224 B14208.19;10893 B14208.96;11751 B14208.21;10893 B14208.108;11751 B14208.23;14302 B14208.24;14482 B14208.25;13387 B14208.2;14595 B14208.4;15105 B14208.94;15414 B14208.8;15105 B14208.107;15414 B14208.12;15695 B14208.14;15795 B14208.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-653669) 67108864, degreeTerms% "03509 1;03516 -1;07007 -1;13387 -1;08224 -1;14595 -1;10893 -2;15105 -2;11751 -2;15414 -2;14302 -1;15695 -1;14482 -1;15795 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨255, (2, 3), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03509 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-363793) 67108864, degreeTerms% "03509 1;03512 -1;08972 -1;13899 -1;10893 -2;15105 -2;11751 -1;15414 -1;13391 -1;15425 -1;14302 -2;15695 -2;14482 -1;15795 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03512 B14208.26;08972 B14208.27;10893 B14208.96;10893 B14208.114;11751 B14208.21;13391 B14208.115;14302 B14208.24;14302 B14208.30;14482 B14208.25;13899 B14208.5;15105 B14208.94;15105 B14208.112;15414 B14208.8;15425 B14208.113;15695 B14208.14;15695 B14208.15;15795 B14208.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-363793) 67108864, degreeTerms% "03509 1;03512 -1;08972 -1;13899 -1;10893 -2;15105 -2;11751 -1;15414 -1;13391 -1;15425 -1;14302 -2;15695 -2;14482 -1;15795 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12132 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1299503) 67108864, degreeTerms% "12132 1;12136 -1;21592 -1;23327 -2;30974 -1;23359 -2;31089 -4;37978 -2;31170 -1;38059 -2;43702 -1;43775 -1;43920 -2;44177 -1;43965 -2;44227 -4;44293 -2;44333 -1;44471 -2;44572 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12136 B14208.31;21592 B14208.32;23327 B14208.33;23327 B14208.34;30974 B14208.35;23359 B14208.36;31089 B14208.37;31089 B14208.38;37978 B14208.39;23359 B14208.40;31089 B14208.41;31089 B14208.42;37978 B14208.43;31170 B14208.44;38059 B14208.45;38059 B14208.46;43702 B14208.47;43775 B14208.48;43920 B14208.49;43920 B14208.50;44177 B14208.51;43965 B14208.52;44227 B14208.100;44227 B14208.101;44293 B14208.55;43965 B14208.56;44227 B14208.102;44227 B14208.131;44293 B14208.59;44333 B14208.60;44471 B14208.61;44471 B14208.62;44572 B14208.63"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12132 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (33513) 33554432, degreeTerms% "12132 1;12135 -1;22027 -1;23327 -1;25361 -1;30974 -1;28241 -2;31089 -2;35190 -2;37978 -2;37915 -1;38059 -1;43678 -1;43702 -1;32465 -1;43920 -1;35497 -1;44177 -1;40948 -2;44227 -2;41540 -2;44293 -2;44399 -1;44471 -1;44517 -1;44572 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12135 B14208.64;22027 B14208.65;23327 B14208.33;25361 B14208.66;30974 B14208.35;28241 B14208.67;31089 B14208.37;35190 B14208.68;37978 B14208.39;28241 B14208.69;31089 B14208.41;35190 B14208.70;37978 B14208.43;37915 B14208.71;38059 B14208.45;43678 B14208.72;43702 B14208.47;32465 B14208.73;43920 B14208.49;35497 B14208.74;44177 B14208.51;40948 B14208.103;44227 B14208.100;41540 B14208.76;44293 B14208.55;40948 B14208.110;44227 B14208.102;41540 B14208.78;44293 B14208.59;44399 B14208.79;44471 B14208.61;44517 B14208.80;44572 B14208.63"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (33513) 33554432, degreeTerms% "12132 1;12135 -1;22027 -1;23327 -1;25361 -1;30974 -1;28241 -2;31089 -2;35190 -2;37978 -2;37915 -1;38059 -1;43678 -1;43702 -1;32465 -1;43920 -1;35497 -1;44177 -1;40948 -2;44227 -2;41540 -2;44293 -2;44399 -1;44471 -1;44517 -1;44572 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12132 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-167603) 67108864, degreeTerms% "12132 1;12134 -1;22588 -1;23359 -1;28241 -2;31089 -2;35190 -1;37978 -1;30761 -1;31170 -1;37915 -2;38059 -2;43678 -1;43702 -1;38364 -1;43965 -1;40948 -2;44227 -2;41540 -1;44293 -1;44308 -1;44333 -1;44399 -2;44471 -2;44517 -1;44572 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12134 B14208.81;22588 B14208.82;23359 B14208.36;28241 B14208.67;31089 B14208.37;28241 B14208.83;31089 B14208.38;35190 B14208.68;37978 B14208.39;30761 B14208.84;31170 B14208.44;37915 B14208.71;38059 B14208.45;37915 B14208.85;38059 B14208.46;43678 B14208.72;43702 B14208.47;38364 B14208.86;43965 B14208.52;40948 B14208.103;44227 B14208.100;40948 B14208.116;44227 B14208.101;41540 B14208.76;44293 B14208.55;44308 B14208.88;44333 B14208.60;44399 B14208.79;44471 B14208.61;44399 B14208.89;44471 B14208.62;44517 B14208.80;44572 B14208.63"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-167603) 67108864, degreeTerms% "12132 1;12134 -1;22588 -1;23359 -1;28241 -2;31089 -2;35190 -1;37978 -1;30761 -1;31170 -1;37915 -2;38059 -2;43678 -1;43702 -1;38364 -1;43965 -1;40948 -2;44227 -2;41540 -1;44293 -1;44308 -1;44333 -1;44399 -2;44471 -2;44517 -1;44572 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5875, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12132 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-53375) 67108864, degreeTerms% "12132 1;12133 -1;30890 -1;43775 -1;32465 -2;43920 -2;35497 -1;44177 -1;38364 -2;43965 -2;40948 -4;44227 -4;41540 -2;44293 -2;44308 -1;44333 -1;44399 -2;44471 -2;44517 -1;44572 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12133 B14208.31;30890 B14208.90;43775 B14208.48;32465 B14208.73;43920 B14208.49;32465 B14208.91;43920 B14208.50;35497 B14208.74;44177 B14208.51;38364 B14208.86;43965 B14208.52;40948 B14208.103;44227 B14208.100;40948 B14208.116;44227 B14208.101;41540 B14208.76;44293 B14208.55;38364 B14208.92;43965 B14208.56;40948 B14208.110;44227 B14208.102;40948 B14208.141;44227 B14208.131;41540 B14208.78;44293 B14208.59;44308 B14208.88;44333 B14208.60;44399 B14208.79;44471 B14208.61;44399 B14208.89;44471 B14208.62;44517 B14208.80;44572 B14208.63"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03705 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1041485) 67108864, degreeTerms% "03705 1;03707 -1;12142 -1;14055 -1;14246 -2;15292 -2;15404 -1;15741 -1;14332 -1;15513 -1;15637 -2;15835 -2;15877 -1;15913 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03707 B14208.142;12142 B14208.143;14055 B14208.144;14246 B14208.145;15292 B14208.146;14246 B14208.147;15292 B14208.148;15404 B14208.149;15741 B14208.150;14332 B14208.151;15513 B14208.152;15637 B14208.153;15835 B14208.154;15637 B14208.155;15835 B14208.156;15877 B14208.157;15913 B14208.158"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03705 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1200047) 67108864, degreeTerms% "03705 1;03715 -1;09405 -1;14055 -1;11683 -2;15292 -2;11925 -1;15741 -1;14173 -1;15513 -1;15361 -2;15835 -2;15780 -1;15913 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03715 B14208.142;09405 B14208.159;11683 B14208.160;11683 B14208.161;11925 B14208.162;14055 B14208.144;15292 B14208.146;15292 B14208.148;15741 B14208.150;14173 B14208.163;15361 B14208.164;15361 B14208.165;15780 B14208.166;15513 B14208.152;15835 B14208.154;15835 B14208.156;15913 B14208.158"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03705 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-483909) 33554432, degreeTerms% "03705 1;03710 -1;09471 -1;14246 -1;11683 -1;15292 -1;11753 -1;15404 -1;11925 -1;15741 -1;14316 -1;15637 -1;15361 -1;15835 -1;15413 -1;15877 -1;15780 -1;15913 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03710 B14208.167;09471 B14208.168;11683 B14208.160;11753 B14208.169;11925 B14208.162;14246 B14208.145;15292 B14208.146;15404 B14208.149;15741 B14208.150;14316 B14208.170;15361 B14208.164;15413 B14208.171;15780 B14208.166;15637 B14208.153;15835 B14208.154;15877 B14208.157;15913 B14208.158"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14272
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14288

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03705 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-483909) 33554432, degreeTerms% "03705 1;03710 -1;09471 -1;14246 -1;11683 -1;15292 -1;11753 -1;15404 -1;11925 -1;15741 -1;14316 -1;15637 -1;15361 -1;15835 -1;15413 -1;15877 -1;15780 -1;15913 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03710 B14208.167;09471 B14208.168;11683 B14208.160;11753 B14208.169;11925 B14208.162;14246 B14208.145;15292 B14208.146;15404 B14208.149;15741 B14208.150;14316 B14208.170;15361 B14208.164;15413 B14208.171;15780 B14208.166;15637 B14208.153;15835 B14208.154;15877 B14208.157;15913 B14208.158"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03705 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-78569) 4194304, degreeTerms% "03705 1;03706 -1;12225 -1;14332 -1;14173 -1;15513 -1;14316 -2;15637 -2;15361 -2;15835 -2;15413 -1;15877 -1;15780 -1;15913 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03706 B14208.142;12225 B14208.172;14173 B14208.163;14316 B14208.170;15361 B14208.164;14316 B14208.173;15361 B14208.165;15413 B14208.171;15780 B14208.166;14332 B14208.151;15513 B14208.152;15637 B14208.153;15835 B14208.154;15637 B14208.155;15835 B14208.156;15877 B14208.157;15913 B14208.158"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12137 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-179903) 67108864, degreeTerms% "12137 1;12142 -1;21593 -1;23370 -1;23379 -2;31095 -2;31108 -1;37979 -1;23421 -1;31185 -1;31195 -2;38065 -2;38075 -1;43703 -1;43782 -1;43982 -1;43991 -2;44239 -2;44252 -1;44578 -1;44057 -1;44411 -1;44421 -2;44642 -2;44656 -1;44747 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12142 B14208.174;21593 B14208.175;23370 B14208.176;23379 B14208.177;31095 B14208.178;23379 B14208.179;31095 B14208.180;31108 B14208.181;37979 B14208.182;23421 B14208.183;31185 B14208.184;31195 B14208.185;38065 B14208.186;31195 B14208.187;38065 B14208.188;38075 B14208.189;43703 B14208.190;43782 B14208.191;43982 B14208.192;43991 B14208.193;44239 B14208.194;43991 B14208.195;44239 B14208.196;44252 B14208.197;44578 B14208.198;44057 B14208.199;44411 B14208.200;44421 B14208.201;44642 B14208.202;44421 B14208.203;44642 B14208.204;44656 B14208.205;44747 B14208.206"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12137 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (1295973) 67108864, degreeTerms% "12137 1;12141 -1;22612 -1;23370 -1;28965 -2;31095 -2;35870 -1;37979 -1;30776 -1;31185 -1;37924 -2;38065 -2;43680 -1;43703 -1;38622 -1;43982 -1;41512 -2;44239 -2;42902 -1;44578 -1;44339 -1;44411 -1;44598 -2;44642 -2;44701 -1;44747 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12141 B14208.174;22612 B14208.207;23370 B14208.176;28965 B14208.208;31095 B14208.178;28965 B14208.209;31095 B14208.180;35870 B14208.210;37979 B14208.182;30776 B14208.211;31185 B14208.184;37924 B14208.212;38065 B14208.186;37924 B14208.213;38065 B14208.188;43680 B14208.214;43703 B14208.190;38622 B14208.215;43982 B14208.192;41512 B14208.216;44239 B14208.194;41512 B14208.217;44239 B14208.196;42902 B14208.218;44578 B14208.198;44339 B14208.219;44411 B14208.200;44598 B14208.220;44642 B14208.202;44598 B14208.221;44642 B14208.204;44701 B14208.222;44747 B14208.206"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12137 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (805713) 67108864, degreeTerms% "12137 1;12140 -1;22641 -1;23379 -1;28965 -1;31095 -1;28997 -1;31108 -1;35870 -1;37979 -1;30785 -1;31195 -1;37924 -1;38065 -1;37937 -1;38075 -1;43680 -1;43703 -1;38655 -1;43991 -1;41512 -1;44239 -1;41536 -1;44252 -1;42902 -1;44578 -1;44349 -1;44421 -1;44598 -1;44642 -1;44612 -1;44656 -1;44701 -1;44747 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12140 B14208.223;22641 B14208.224;23379 B14208.177;28965 B14208.208;31095 B14208.178;28997 B14208.225;31108 B14208.181;35870 B14208.210;37979 B14208.182;30785 B14208.226;31195 B14208.185;37924 B14208.212;38065 B14208.186;37937 B14208.227;38075 B14208.189;43680 B14208.214;43703 B14208.190;38655 B14208.228;43991 B14208.193;41512 B14208.216;44239 B14208.194;41536 B14208.229;44252 B14208.197;42902 B14208.218;44578 B14208.198;44349 B14208.230;44421 B14208.201;44598 B14208.220;44642 B14208.202;44612 B14208.231;44656 B14208.205;44701 B14208.222;44747 B14208.206"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (805713) 67108864, degreeTerms% "12137 1;12140 -1;22641 -1;23379 -1;28965 -1;31095 -1;28997 -1;31108 -1;35870 -1;37979 -1;30785 -1;31195 -1;37924 -1;38065 -1;37937 -1;38075 -1;43680 -1;43703 -1;38655 -1;43991 -1;41512 -1;44239 -1;41536 -1;44252 -1;42902 -1;44578 -1;44349 -1;44421 -1;44598 -1;44642 -1;44612 -1;44656 -1;44701 -1;44747 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12137 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-127155) 8388608, degreeTerms% "12137 1;12139 -1;23169 -1;23421 -1;30776 -1;31185 -1;30785 -2;31195 -2;37924 -2;38065 -2;37937 -1;38075 -1;43680 -1;43703 -1;44033 -1;44057 -1;44339 -1;44411 -1;44349 -2;44421 -2;44598 -2;44642 -2;44612 -1;44656 -1;44701 -1;44747 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12139 B14208.174;23169 B14208.232;23421 B14208.183;30776 B14208.211;31185 B14208.184;30785 B14208.226;31195 B14208.185;37924 B14208.212;38065 B14208.186;30785 B14208.233;31195 B14208.187;37924 B14208.213;38065 B14208.188;37937 B14208.227;38075 B14208.189;43680 B14208.214;43703 B14208.190;44033 B14208.234;44057 B14208.199;44339 B14208.219;44411 B14208.200;44349 B14208.230;44421 B14208.201;44598 B14208.220;44642 B14208.202;44349 B14208.235;44421 B14208.203;44598 B14208.221;44642 B14208.204;44612 B14208.231;44656 B14208.205;44701 B14208.222;44747 B14208.206"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12137 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1563463) 67108864, degreeTerms% "12137 1;12138 -1;37867 -1;43782 -1;38622 -1;43982 -1;38655 -2;43991 -2;41512 -2;44239 -2;41536 -1;44252 -1;42902 -1;44578 -1;44033 -1;44057 -1;44339 -1;44411 -1;44349 -2;44421 -2;44598 -2;44642 -2;44612 -1;44656 -1;44701 -1;44747 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12138 B14208.174;37867 B14208.236;43782 B14208.191;38622 B14208.215;43982 B14208.192;38655 B14208.228;43991 B14208.193;41512 B14208.216;44239 B14208.194;38655 B14208.237;43991 B14208.195;41512 B14208.217;44239 B14208.196;41536 B14208.229;44252 B14208.197;42902 B14208.218;44578 B14208.198;44033 B14208.234;44057 B14208.199;44339 B14208.219;44411 B14208.200;44349 B14208.230;44421 B14208.201;44598 B14208.220;44642 B14208.202;44349 B14208.235;44421 B14208.203;44598 B14208.221;44642 B14208.204;44612 B14208.231;44656 B14208.205;44701 B14208.222;44747 B14208.206"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03733 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-889255) 67108864, degreeTerms% "03733 1;03735 -1;12148 -1;14081 -2;15318 -1;14252 -1;15342 -2;15758 -1;14338 -1;15538 -2;15851 -1;15643 -1;15865 -2;15922 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03735 B14208.142;12148 B14208.143;14081 B14208.144;14081 B14208.145;15318 B14208.146;14252 B14208.147;15342 B14208.148;15342 B14208.238;15758 B14208.150;14338 B14208.151;15538 B14208.152;15538 B14208.153;15851 B14208.154;15643 B14208.155;15865 B14208.156;15865 B14208.239;15922 B14208.158"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03733 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-555879) 67108864, degreeTerms% "03733 1;03742 -1;09428 -1;14081 -1;11703 -1;15318 -1;11721 -1;15342 -1;11935 -1;15758 -1;14204 -1;15538 -1;15373 -1;15851 -1;15397 -1;15865 -1;15785 -1;15922 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03742 B14208.240;09428 B14208.159;11703 B14208.160;11721 B14208.161;11935 B14208.162;14081 B14208.144;15318 B14208.146;15342 B14208.148;15758 B14208.150;14204 B14208.163;15373 B14208.164;15397 B14208.165;15785 B14208.166;15538 B14208.152;15851 B14208.154;15865 B14208.156;15922 B14208.158"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-555879) 67108864, degreeTerms% "03733 1;03742 -1;09428 -1;14081 -1;11703 -1;15318 -1;11721 -1;15342 -1;11935 -1;15758 -1;14204 -1;15538 -1;15373 -1;15851 -1;15397 -1;15865 -1;15785 -1;15922 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03733 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-648537) 33554432, degreeTerms% "03733 1;03738 -1;09484 -1;14252 -1;11721 -2;15342 -2;11935 -1;15758 -1;14323 -1;15643 -1;15397 -2;15865 -2;15785 -1;15922 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03738 B14208.142;09484 B14208.241;11721 B14208.161;11721 B14208.169;11935 B14208.162;14252 B14208.147;15342 B14208.148;15342 B14208.238;15758 B14208.150;14323 B14208.173;15397 B14208.165;15397 B14208.242;15785 B14208.166;15643 B14208.155;15865 B14208.156;15865 B14208.239;15922 B14208.158"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03733 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-595361) 67108864, degreeTerms% "03733 1;03734 -1;12231 -1;14338 -1;14204 -2;15538 -2;15373 -1;15851 -1;14323 -1;15643 -1;15397 -2;15865 -2;15785 -1;15922 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03734 B14208.142;12231 B14208.172;14204 B14208.163;14204 B14208.170;15373 B14208.164;14323 B14208.173;15397 B14208.165;15397 B14208.242;15785 B14208.166;14338 B14208.151;15538 B14208.152;15538 B14208.153;15851 B14208.154;15643 B14208.155;15865 B14208.156;15865 B14208.239;15922 B14208.158"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12143 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-447933) 67108864, degreeTerms% "12143 1;12148 -1;21594 -1;23371 -2;31096 -1;23380 -1;31097 -2;37980 -1;23422 -1;31186 -2;38066 -1;31196 -1;38067 -2;43704 -1;43783 -1;43983 -2;44240 -1;43992 -1;44241 -2;44579 -1;44058 -1;44412 -2;44643 -1;44422 -1;44644 -2;44748 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12148 B14208.174;21594 B14208.175;23371 B14208.176;23371 B14208.177;31096 B14208.178;23380 B14208.179;31097 B14208.180;31097 B14208.181;37980 B14208.182;23422 B14208.183;31186 B14208.184;31186 B14208.185;38066 B14208.186;31196 B14208.187;38067 B14208.188;38067 B14208.189;43704 B14208.190;43783 B14208.191;43983 B14208.192;43983 B14208.193;44240 B14208.194;43992 B14208.195;44241 B14208.196;44241 B14208.197;44579 B14208.198;44058 B14208.199;44412 B14208.200;44412 B14208.201;44643 B14208.202;44422 B14208.203;44644 B14208.204;44644 B14208.205;44748 B14208.206"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12143 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (76923) 33554432, degreeTerms% "12143 1;12147 -1;22616 -1;23371 -1;28969 -1;31096 -1;28973 -1;31097 -1;35872 -1;37980 -1;30777 -1;31186 -1;37925 -1;38066 -1;37926 -1;38067 -1;43681 -1;43704 -1;38628 -1;43983 -1;41515 -1;44240 -1;41518 -1;44241 -1;42905 -1;44579 -1;44340 -1;44412 -1;44599 -1;44643 -1;44600 -1;44644 -1;44702 -1;44748 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12147 B14208.243;22616 B14208.207;23371 B14208.176;28969 B14208.208;31096 B14208.178;28973 B14208.209;31097 B14208.180;35872 B14208.210;37980 B14208.182;30777 B14208.211;31186 B14208.184;37925 B14208.212;38066 B14208.186;37926 B14208.213;38067 B14208.188;43681 B14208.214;43704 B14208.190;38628 B14208.215;43983 B14208.192;41515 B14208.216;44240 B14208.194;41518 B14208.217;44241 B14208.196;42905 B14208.218;44579 B14208.198;44340 B14208.219;44412 B14208.200;44599 B14208.220;44643 B14208.202;44600 B14208.221;44644 B14208.204;44702 B14208.222;44748 B14208.206"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (76923) 33554432, degreeTerms% "12143 1;12147 -1;22616 -1;23371 -1;28969 -1;31096 -1;28973 -1;31097 -1;35872 -1;37980 -1;30777 -1;31186 -1;37925 -1;38066 -1;37926 -1;38067 -1;43681 -1;43704 -1;38628 -1;43983 -1;41515 -1;44240 -1;41518 -1;44241 -1;42905 -1;44579 -1;44340 -1;44412 -1;44599 -1;44643 -1;44600 -1;44644 -1;44702 -1;44748 -1"⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK14 H w D hD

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

end EN.Certificate.ReplayDegreeRows.Rows14288
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14304

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12143 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (5743) 8388608, degreeTerms% "12143 1;12146 -1;22642 -1;23380 -1;28973 -2;31097 -2;35872 -1;37980 -1;30786 -1;31196 -1;37926 -2;38067 -2;43681 -1;43704 -1;38657 -1;43992 -1;41518 -2;44241 -2;42905 -1;44579 -1;44350 -1;44422 -1;44600 -2;44644 -2;44702 -1;44748 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12146 B14208.174;22642 B14208.244;23380 B14208.179;28973 B14208.209;31097 B14208.180;28973 B14208.225;31097 B14208.181;35872 B14208.210;37980 B14208.182;30786 B14208.233;31196 B14208.187;37926 B14208.213;38067 B14208.188;37926 B14208.227;38067 B14208.189;43681 B14208.214;43704 B14208.190;38657 B14208.237;43992 B14208.195;41518 B14208.217;44241 B14208.196;41518 B14208.229;44241 B14208.197;42905 B14208.218;44579 B14208.198;44350 B14208.235;44422 B14208.203;44600 B14208.221;44644 B14208.204;44600 B14208.231;44644 B14208.205;44702 B14208.222;44748 B14208.206"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12143 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-569129) 67108864, degreeTerms% "12143 1;12145 -1;23170 -1;23422 -1;30777 -2;31186 -2;37925 -1;38066 -1;30786 -1;31196 -1;37926 -2;38067 -2;43681 -1;43704 -1;44034 -1;44058 -1;44340 -2;44412 -2;44599 -1;44643 -1;44350 -1;44422 -1;44600 -2;44644 -2;44702 -1;44748 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12145 B14208.174;23170 B14208.232;23422 B14208.183;30777 B14208.211;31186 B14208.184;30777 B14208.226;31186 B14208.185;37925 B14208.212;38066 B14208.186;30786 B14208.233;31196 B14208.187;37926 B14208.213;38067 B14208.188;37926 B14208.227;38067 B14208.189;43681 B14208.214;43704 B14208.190;44034 B14208.234;44058 B14208.199;44340 B14208.219;44412 B14208.200;44340 B14208.230;44412 B14208.201;44599 B14208.220;44643 B14208.202;44350 B14208.235;44422 B14208.203;44600 B14208.221;44644 B14208.204;44600 B14208.231;44644 B14208.205;44702 B14208.222;44748 B14208.206"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12143 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1906781) 67108864, degreeTerms% "12143 1;12144 -1;37869 -1;43783 -1;38628 -2;43983 -2;41515 -1;44240 -1;38657 -1;43992 -1;41518 -2;44241 -2;42905 -1;44579 -1;44034 -1;44058 -1;44340 -2;44412 -2;44599 -1;44643 -1;44350 -1;44422 -1;44600 -2;44644 -2;44702 -1;44748 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12144 B14208.174;37869 B14208.236;43783 B14208.191;38628 B14208.215;43983 B14208.192;38628 B14208.228;43983 B14208.193;41515 B14208.216;44240 B14208.194;38657 B14208.237;43992 B14208.195;41518 B14208.217;44241 B14208.196;41518 B14208.229;44241 B14208.197;42905 B14208.218;44579 B14208.198;44034 B14208.234;44058 B14208.199;44340 B14208.219;44412 B14208.200;44340 B14208.230;44412 B14208.201;44599 B14208.220;44643 B14208.202;44350 B14208.235;44422 B14208.203;44600 B14208.221;44644 B14208.204;44600 B14208.231;44644 B14208.205;44702 B14208.222;44748 B14208.206"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12149 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-89323) 8388608, degreeTerms% "12149 1;12154 -1;21595 -1;23373 -1;23382 -2;31099 -2;31110 -1;37982 -1;23424 -1;31188 -1;31198 -2;38068 -2;38077 -1;43705 -1;43777 -1;43984 -1;43993 -2;44242 -2;44253 -1;44580 -1;44059 -1;44413 -1;44423 -2;44645 -2;44657 -1;44749 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12154 B14208.174;21595 B14208.175;23373 B14208.176;23382 B14208.177;31099 B14208.178;23382 B14208.179;31099 B14208.180;31110 B14208.181;37982 B14208.182;23424 B14208.183;31188 B14208.184;31198 B14208.185;38068 B14208.186;31198 B14208.187;38068 B14208.188;38077 B14208.189;43705 B14208.190;43777 B14208.191;43984 B14208.192;43993 B14208.193;44242 B14208.194;43993 B14208.195;44242 B14208.196;44253 B14208.197;44580 B14208.198;44059 B14208.199;44413 B14208.200;44423 B14208.201;44645 B14208.202;44423 B14208.203;44645 B14208.204;44657 B14208.205;44749 B14208.206"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12149 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (397479) 33554432, degreeTerms% "12149 1;12153 -1;22617 -1;23373 -1;28974 -2;31099 -2;35874 -1;37982 -1;30778 -1;31188 -1;37927 -2;38068 -2;43682 -1;43705 -1;38625 -1;43984 -1;41520 -2;44242 -2;42908 -1;44580 -1;44341 -1;44413 -1;44601 -2;44645 -2;44703 -1;44749 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12153 B14208.174;22617 B14208.207;23373 B14208.176;28974 B14208.208;31099 B14208.178;28974 B14208.209;31099 B14208.180;35874 B14208.210;37982 B14208.182;30778 B14208.211;31188 B14208.184;37927 B14208.212;38068 B14208.186;37927 B14208.213;38068 B14208.188;43682 B14208.214;43705 B14208.190;38625 B14208.215;43984 B14208.192;41520 B14208.216;44242 B14208.194;41520 B14208.217;44242 B14208.196;42908 B14208.218;44580 B14208.198;44341 B14208.219;44413 B14208.200;44601 B14208.220;44645 B14208.202;44601 B14208.221;44645 B14208.204;44703 B14208.222;44749 B14208.206"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12149 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (863023) 67108864, degreeTerms% "12149 1;12152 -1;22643 -1;23382 -1;28974 -1;31099 -1;28998 -1;31110 -1;35874 -1;37982 -1;30787 -1;31198 -1;37927 -1;38068 -1;37938 -1;38077 -1;43682 -1;43705 -1;38646 -1;43993 -1;41520 -1;44242 -1;41538 -1;44253 -1;42908 -1;44580 -1;44351 -1;44423 -1;44601 -1;44645 -1;44613 -1;44657 -1;44703 -1;44749 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12152 B14208.223;22643 B14208.224;23382 B14208.177;28974 B14208.208;31099 B14208.178;28998 B14208.225;31110 B14208.181;35874 B14208.210;37982 B14208.182;30787 B14208.226;31198 B14208.185;37927 B14208.212;38068 B14208.186;37938 B14208.227;38077 B14208.189;43682 B14208.214;43705 B14208.190;38646 B14208.228;43993 B14208.193;41520 B14208.216;44242 B14208.194;41538 B14208.229;44253 B14208.197;42908 B14208.218;44580 B14208.198;44351 B14208.230;44423 B14208.201;44601 B14208.220;44645 B14208.202;44613 B14208.231;44657 B14208.205;44703 B14208.222;44749 B14208.206"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (863023) 67108864, degreeTerms% "12149 1;12152 -1;22643 -1;23382 -1;28974 -1;31099 -1;28998 -1;31110 -1;35874 -1;37982 -1;30787 -1;31198 -1;37927 -1;38068 -1;37938 -1;38077 -1;43682 -1;43705 -1;38646 -1;43993 -1;41520 -1;44242 -1;41538 -1;44253 -1;42908 -1;44580 -1;44351 -1;44423 -1;44601 -1;44645 -1;44613 -1;44657 -1;44703 -1;44749 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12149 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (72053) 16777216, degreeTerms% "12149 1;12151 -1;23171 -1;23424 -1;30778 -1;31188 -1;30787 -2;31198 -2;37927 -2;38068 -2;37938 -1;38077 -1;43682 -1;43705 -1;44035 -1;44059 -1;44341 -1;44413 -1;44351 -2;44423 -2;44601 -2;44645 -2;44613 -1;44657 -1;44703 -1;44749 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12151 B14208.174;23171 B14208.232;23424 B14208.183;30778 B14208.211;31188 B14208.184;30787 B14208.226;31198 B14208.185;37927 B14208.212;38068 B14208.186;30787 B14208.233;31198 B14208.187;37927 B14208.213;38068 B14208.188;37938 B14208.227;38077 B14208.189;43682 B14208.214;43705 B14208.190;44035 B14208.234;44059 B14208.199;44341 B14208.219;44413 B14208.200;44351 B14208.230;44423 B14208.201;44601 B14208.220;44645 B14208.202;44351 B14208.235;44423 B14208.203;44601 B14208.221;44645 B14208.204;44613 B14208.231;44657 B14208.205;44703 B14208.222;44749 B14208.206"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12149 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1194277) 67108864, degreeTerms% "12149 1;12150 -1;37855 -1;43777 -1;38625 -1;43984 -1;38646 -2;43993 -2;41520 -2;44242 -2;41538 -1;44253 -1;42908 -1;44580 -1;44035 -1;44059 -1;44341 -1;44413 -1;44351 -2;44423 -2;44601 -2;44645 -2;44613 -1;44657 -1;44703 -1;44749 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12150 B14208.174;37855 B14208.236;43777 B14208.191;38625 B14208.215;43984 B14208.192;38646 B14208.228;43993 B14208.193;41520 B14208.216;44242 B14208.194;38646 B14208.237;43993 B14208.195;41520 B14208.217;44242 B14208.196;41538 B14208.229;44253 B14208.197;42908 B14208.218;44580 B14208.198;44035 B14208.234;44059 B14208.199;44341 B14208.219;44413 B14208.200;44351 B14208.230;44423 B14208.201;44601 B14208.220;44645 B14208.202;44351 B14208.235;44423 B14208.203;44601 B14208.221;44645 B14208.204;44613 B14208.231;44657 B14208.205;44703 B14208.222;44749 B14208.206"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03668 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-491879) 67108864, degreeTerms% "03668 1;03670 -1;12161 -1;14062 -1;14134 -1;15268 -1;14266 -1;15297 -1;15341 -1;15712 -1;14367 -1;15525 -1;15587 -1;15825 -1;15675 -1;15845 -1;15863 -1;15898 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03670 B14208.142;12161 B14208.143;14062 B14208.144;14134 B14208.145;15268 B14208.146;14266 B14208.147;15297 B14208.245;15341 B14208.149;15712 B14208.150;14367 B14208.151;15525 B14208.152;15587 B14208.153;15825 B14208.154;15675 B14208.155;15845 B14208.246;15863 B14208.157;15898 B14208.158"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03668 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-784741) 67108864, degreeTerms% "03668 1;03682 -1;09372 -1;14062 -1;11620 -1;15268 -1;11645 -1;15297 -1;11914 -1;15712 -1;14117 -1;15525 -1;15273 -1;15825 -1;15308 -1;15845 -1;15717 -1;15898 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03682 B14208.142;09372 B14208.159;11620 B14208.160;11645 B14208.161;11914 B14208.162;14062 B14208.144;15268 B14208.146;15297 B14208.245;15712 B14208.150;14117 B14208.163;15273 B14208.164;15308 B14208.247;15717 B14208.166;15525 B14208.152;15825 B14208.154;15845 B14208.246;15898 B14208.158"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03668 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-792275) 67108864, degreeTerms% "03668 1;03677 -1;09391 -1;14134 -1;11620 -1;15268 -1;11676 -1;15341 -1;11914 -1;15712 -1;14159 -1;15587 -1;15273 -1;15825 -1;15346 -1;15863 -1;15717 -1;15898 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03677 B14208.142;09391 B14208.168;11620 B14208.160;11676 B14208.169;11914 B14208.162;14134 B14208.145;15268 B14208.146;15341 B14208.149;15712 B14208.150;14159 B14208.170;15273 B14208.164;15346 B14208.171;15717 B14208.166;15587 B14208.153;15825 B14208.154;15863 B14208.157;15898 B14208.158"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03668 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-612253) 67108864, degreeTerms% "03668 1;03673 -1;09464 -1;14266 -1;11645 -1;15297 -1;11676 -1;15341 -1;11914 -1;15712 -1;14309 -1;15675 -1;15308 -1;15845 -1;15346 -1;15863 -1;15717 -1;15898 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03673 B14208.142;09464 B14208.241;11645 B14208.161;11676 B14208.169;11914 B14208.162;14266 B14208.147;15297 B14208.245;15341 B14208.149;15712 B14208.150;14309 B14208.173;15308 B14208.247;15346 B14208.171;15717 B14208.166;15675 B14208.155;15845 B14208.246;15863 B14208.157;15898 B14208.158"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03668 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-40611) 8388608, degreeTerms% "03668 1;03669 -1;12212 -1;14367 -1;14117 -1;15525 -1;14159 -1;15587 -1;15273 -1;15825 -1;14309 -1;15675 -1;15308 -1;15845 -1;15346 -1;15863 -1;15717 -1;15898 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03669 B14208.142;12212 B14208.172;14117 B14208.163;14159 B14208.170;15273 B14208.164;14309 B14208.173;15308 B14208.247;15346 B14208.171;15717 B14208.166;14367 B14208.151;15525 B14208.152;15587 B14208.153;15825 B14208.154;15675 B14208.155;15845 B14208.246;15863 B14208.157;15898 B14208.158"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12155 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-100913) 33554432, degreeTerms% "12155 1;12161 -1;21596 -1;23374 -1;23383 -1;31100 -1;23387 -1;31101 -1;31112 -1;37983 -1;23428 -1;31190 -1;31200 -1;38069 -1;31206 -1;38071 -1;38080 -1;43706 -1;43785 -1;43987 -1;43996 -1;44246 -1;43999 -1;44247 -1;44257 -1;44584 -1;44064 -1;44418 -1;44428 -1;44650 -1;44432 -1;44652 -1;44662 -1;44750 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12161 B14208.174;21596 B14208.175;23374 B14208.176;23383 B14208.177;31100 B14208.178;23387 B14208.179;31101 B14208.180;31112 B14208.181;37983 B14208.182;23428 B14208.183;31190 B14208.184;31200 B14208.185;38069 B14208.186;31206 B14208.187;38071 B14208.188;38080 B14208.189;43706 B14208.190;43785 B14208.191;43987 B14208.192;43996 B14208.193;44246 B14208.194;43999 B14208.195;44247 B14208.196;44257 B14208.197;44584 B14208.198;44064 B14208.199;44418 B14208.200;44428 B14208.201;44650 B14208.202;44432 B14208.203;44652 B14208.204;44662 B14208.205;44750 B14208.206"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12155 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-314957) 67108864, degreeTerms% "12155 1;12160 -1;22613 -1;23374 -1;28958 -1;31100 -1;28966 -1;31101 -1;35865 -1;37983 -1;30780 -1;31190 -1;37928 -1;38069 -1;37930 -1;38071 -1;43683 -1;43706 -1;38612 -1;43987 -1;41493 -1;44246 -1;41501 -1;44247 -1;42897 -1;44584 -1;44346 -1;44418 -1;44606 -1;44650 -1;44608 -1;44652 -1;44704 -1;44750 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12160 B14208.174;22613 B14208.207;23374 B14208.176;28958 B14208.208;31100 B14208.178;28966 B14208.209;31101 B14208.180;35865 B14208.210;37983 B14208.182;30780 B14208.211;31190 B14208.184;37928 B14208.212;38069 B14208.186;37930 B14208.213;38071 B14208.188;43683 B14208.214;43706 B14208.190;38612 B14208.215;43987 B14208.192;41493 B14208.216;44246 B14208.194;41501 B14208.217;44247 B14208.196;42897 B14208.218;44584 B14208.198;44346 B14208.219;44418 B14208.200;44606 B14208.220;44650 B14208.202;44608 B14208.221;44652 B14208.204;44704 B14208.222;44750 B14208.206"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14304
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14320

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12155 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-143997) 16777216, degreeTerms% "12155 1;12159 -1;22624 -1;23383 -1;28958 -1;31100 -1;28982 -1;31112 -1;35865 -1;37983 -1;30789 -1;31200 -1;37928 -1;38069 -1;37941 -1;38080 -1;43683 -1;43706 -1;38618 -1;43996 -1;41493 -1;44246 -1;41508 -1;44257 -1;42897 -1;44584 -1;44356 -1;44428 -1;44606 -1;44650 -1;44618 -1;44662 -1;44704 -1;44750 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12159 B14208.174;22624 B14208.224;23383 B14208.177;28958 B14208.208;31100 B14208.178;28982 B14208.225;31112 B14208.181;35865 B14208.210;37983 B14208.182;30789 B14208.226;31200 B14208.185;37928 B14208.212;38069 B14208.186;37941 B14208.227;38080 B14208.189;43683 B14208.214;43706 B14208.190;38618 B14208.228;43996 B14208.193;41493 B14208.216;44246 B14208.194;41508 B14208.229;44257 B14208.197;42897 B14208.218;44584 B14208.198;44356 B14208.230;44428 B14208.201;44606 B14208.220;44650 B14208.202;44618 B14208.231;44662 B14208.205;44704 B14208.222;44750 B14208.206"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12155 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-251731) 16777216, degreeTerms% "12155 1;12158 -1;22644 -1;23387 -1;28966 -1;31101 -1;28982 -1;31112 -1;35865 -1;37983 -1;30795 -1;31206 -1;37930 -1;38071 -1;37941 -1;38080 -1;43683 -1;43706 -1;38653 -1;43999 -1;41501 -1;44247 -1;41508 -1;44257 -1;42897 -1;44584 -1;44360 -1;44432 -1;44608 -1;44652 -1;44618 -1;44662 -1;44704 -1;44750 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12158 B14208.174;22644 B14208.244;23387 B14208.179;28966 B14208.209;31101 B14208.180;28982 B14208.225;31112 B14208.181;35865 B14208.210;37983 B14208.182;30795 B14208.233;31206 B14208.187;37930 B14208.213;38071 B14208.188;37941 B14208.227;38080 B14208.189;43683 B14208.214;43706 B14208.190;38653 B14208.237;43999 B14208.195;41501 B14208.217;44247 B14208.196;41508 B14208.229;44257 B14208.197;42897 B14208.218;44584 B14208.198;44360 B14208.235;44432 B14208.203;44608 B14208.221;44652 B14208.204;44618 B14208.231;44662 B14208.205;44704 B14208.222;44750 B14208.206"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12155 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (26329) 16777216, degreeTerms% "12155 1;12157 -1;23175 -1;23428 -1;30780 -1;31190 -1;30789 -1;31200 -1;37928 -1;38069 -1;30795 -1;31206 -1;37930 -1;38071 -1;37941 -1;38080 -1;43683 -1;43706 -1;44040 -1;44064 -1;44346 -1;44418 -1;44356 -1;44428 -1;44606 -1;44650 -1;44360 -1;44432 -1;44608 -1;44652 -1;44618 -1;44662 -1;44704 -1;44750 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12157 B14208.174;23175 B14208.232;23428 B14208.183;30780 B14208.211;31190 B14208.184;30789 B14208.226;31200 B14208.185;37928 B14208.212;38069 B14208.186;30795 B14208.233;31206 B14208.187;37930 B14208.213;38071 B14208.188;37941 B14208.227;38080 B14208.189;43683 B14208.214;43706 B14208.190;44040 B14208.234;44064 B14208.199;44346 B14208.219;44418 B14208.200;44356 B14208.230;44428 B14208.201;44606 B14208.220;44650 B14208.202;44360 B14208.235;44432 B14208.203;44608 B14208.221;44652 B14208.204;44618 B14208.231;44662 B14208.205;44704 B14208.222;44750 B14208.206"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12155 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-226971) 33554432, degreeTerms% "12155 1;12156 -1;37863 -1;43785 -1;38612 -1;43987 -1;38618 -1;43996 -1;41493 -1;44246 -1;38653 -1;43999 -1;41501 -1;44247 -1;41508 -1;44257 -1;42897 -1;44584 -1;44040 -1;44064 -1;44346 -1;44418 -1;44356 -1;44428 -1;44606 -1;44650 -1;44360 -1;44432 -1;44608 -1;44652 -1;44618 -1;44662 -1;44704 -1;44750 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12156 B14208.174;37863 B14208.236;43785 B14208.191;38612 B14208.215;43987 B14208.192;38618 B14208.228;43996 B14208.193;41493 B14208.216;44246 B14208.194;38653 B14208.237;43999 B14208.195;41501 B14208.217;44247 B14208.196;41508 B14208.229;44257 B14208.197;42897 B14208.218;44584 B14208.198;44040 B14208.234;44064 B14208.199;44346 B14208.219;44418 B14208.200;44356 B14208.230;44428 B14208.201;44606 B14208.220;44650 B14208.202;44360 B14208.235;44432 B14208.203;44608 B14208.221;44652 B14208.204;44618 B14208.231;44662 B14208.205;44704 B14208.222;44750 B14208.206"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03719 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-957683) 67108864, degreeTerms% "03719 1;03720 -1;12167 -1;14068 -1;14273 -2;15304 -2;15409 -1;15752 -1;14349 -1;15518 -1;15656 -2;15840 -2;15880 -1;15917 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03720 B14208.142;12167 B14208.172;14068 B14208.163;14273 B14208.170;15304 B14208.164;14273 B14208.173;15304 B14208.165;15409 B14208.171;15752 B14208.166;14349 B14208.151;15518 B14208.152;15656 B14208.153;15840 B14208.154;15656 B14208.155;15840 B14208.156;15880 B14208.157;15917 B14208.158"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03719 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-519049) 67108864, degreeTerms% "03719 1;03727 -1;09410 -1;14068 -1;11689 -2;15304 -2;11930 -1;15752 -1;14066 -1;15518 -1;15302 -2;15840 -2;15750 -1;15917 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03727 B14208.142;09410 B14208.159;11689 B14208.160;11689 B14208.161;11930 B14208.162;14066 B14208.144;15302 B14208.146;15302 B14208.148;15750 B14208.150;14068 B14208.163;15304 B14208.164;15304 B14208.165;15752 B14208.166;15518 B14208.152;15840 B14208.154;15840 B14208.156;15917 B14208.158"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03719 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-844817) 67108864, degreeTerms% "03719 1;03723 -1;09477 -1;14273 -1;11689 -1;15304 -1;11758 -1;15409 -1;11930 -1;15752 -1;14270 -1;15656 -1;15302 -1;15840 -1;15407 -1;15880 -1;15750 -1;15917 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03723 B14208.167;09477 B14208.168;11689 B14208.160;11758 B14208.169;11930 B14208.162;14270 B14208.145;15302 B14208.146;15407 B14208.149;15750 B14208.150;14273 B14208.170;15304 B14208.164;15409 B14208.171;15752 B14208.166;15656 B14208.153;15840 B14208.154;15880 B14208.157;15917 B14208.158"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-844817) 67108864, degreeTerms% "03719 1;03723 -1;09477 -1;14273 -1;11689 -1;15304 -1;11758 -1;15409 -1;11930 -1;15752 -1;14270 -1;15656 -1;15302 -1;15840 -1;15407 -1;15880 -1;15750 -1;15917 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03719 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1260239) 67108864, degreeTerms% "03719 1;03721 -1;12164 -1;14349 -1;14066 -1;15518 -1;14270 -2;15656 -2;15302 -2;15840 -2;15407 -1;15880 -1;15750 -1;15917 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03721 B14208.142;12164 B14208.143;14066 B14208.144;14270 B14208.145;15302 B14208.146;14270 B14208.147;15302 B14208.148;15407 B14208.149;15750 B14208.150;14349 B14208.151;15518 B14208.152;15656 B14208.153;15840 B14208.154;15656 B14208.155;15840 B14208.156;15880 B14208.157;15917 B14208.158"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12162 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (63375) 33554432, degreeTerms% "12162 1;12167 -1;21597 -1;23375 -1;23388 -2;31102 -2;31115 -1;37985 -1;23425 -1;31189 -1;31203 -2;38070 -2;38082 -1;43707 -1;43786 -1;43988 -1;44000 -2;44248 -2;44259 -1;44585 -1;44062 -1;44417 -1;44430 -2;44651 -2;44663 -1;44751 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12167 B14208.174;21597 B14208.175;23375 B14208.176;23388 B14208.177;31102 B14208.178;23388 B14208.179;31102 B14208.180;31115 B14208.181;37985 B14208.182;23425 B14208.183;31189 B14208.184;31203 B14208.185;38070 B14208.186;31203 B14208.187;38070 B14208.188;38082 B14208.189;43707 B14208.190;43786 B14208.191;43988 B14208.192;44000 B14208.193;44248 B14208.194;44000 B14208.195;44248 B14208.196;44259 B14208.197;44585 B14208.198;44062 B14208.199;44417 B14208.200;44430 B14208.201;44651 B14208.202;44430 B14208.203;44651 B14208.204;44663 B14208.205;44751 B14208.206"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12162 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (188239) 33554432, degreeTerms% "12162 1;12166 -1;22614 -1;23375 -1;28967 -2;31102 -2;35871 -1;37985 -1;30779 -1;31189 -1;37929 -2;38070 -2;43684 -1;43707 -1;38623 -1;43988 -1;41514 -2;44248 -2;42904 -1;44585 -1;44345 -1;44417 -1;44607 -2;44651 -2;44705 -1;44751 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12166 B14208.174;22614 B14208.207;23375 B14208.176;28967 B14208.208;31102 B14208.178;28967 B14208.209;31102 B14208.180;35871 B14208.210;37985 B14208.182;30779 B14208.211;31189 B14208.184;37929 B14208.212;38070 B14208.186;37929 B14208.213;38070 B14208.188;43684 B14208.214;43707 B14208.190;38623 B14208.215;43988 B14208.192;41514 B14208.216;44248 B14208.194;41514 B14208.217;44248 B14208.196;42904 B14208.218;44585 B14208.198;44345 B14208.219;44417 B14208.200;44607 B14208.220;44651 B14208.202;44607 B14208.221;44651 B14208.204;44705 B14208.222;44751 B14208.206"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12162 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-166001) 67108864, degreeTerms% "12162 1;12165 -1;22645 -1;23388 -1;28967 -1;31102 -1;28999 -1;31115 -1;35871 -1;37985 -1;30792 -1;31203 -1;37929 -1;38070 -1;37943 -1;38082 -1;43684 -1;43707 -1;38656 -1;44000 -1;41514 -1;44248 -1;41537 -1;44259 -1;42904 -1;44585 -1;44358 -1;44430 -1;44607 -1;44651 -1;44619 -1;44663 -1;44705 -1;44751 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12165 B14208.223;22645 B14208.224;23388 B14208.177;28967 B14208.208;31102 B14208.178;28999 B14208.225;31115 B14208.181;35871 B14208.210;37985 B14208.182;30792 B14208.226;31203 B14208.185;37929 B14208.212;38070 B14208.186;37943 B14208.227;38082 B14208.189;43684 B14208.214;43707 B14208.190;38656 B14208.228;44000 B14208.193;41514 B14208.216;44248 B14208.194;41537 B14208.229;44259 B14208.197;42904 B14208.218;44585 B14208.198;44358 B14208.230;44430 B14208.201;44607 B14208.220;44651 B14208.202;44619 B14208.231;44663 B14208.205;44705 B14208.222;44751 B14208.206"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-166001) 67108864, degreeTerms% "12162 1;12165 -1;22645 -1;23388 -1;28967 -1;31102 -1;28999 -1;31115 -1;35871 -1;37985 -1;30792 -1;31203 -1;37929 -1;38070 -1;37943 -1;38082 -1;43684 -1;43707 -1;38656 -1;44000 -1;41514 -1;44248 -1;41537 -1;44259 -1;42904 -1;44585 -1;44358 -1;44430 -1;44607 -1;44651 -1;44619 -1;44663 -1;44705 -1;44751 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12162 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (242341) 67108864, degreeTerms% "12162 1;12164 -1;23172 -1;23425 -1;30779 -1;31189 -1;30792 -2;31203 -2;37929 -2;38070 -2;37943 -1;38082 -1;43684 -1;43707 -1;44038 -1;44062 -1;44345 -1;44417 -1;44358 -2;44430 -2;44607 -2;44651 -2;44619 -1;44663 -1;44705 -1;44751 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12164 B14208.174;23172 B14208.232;23425 B14208.183;30779 B14208.211;31189 B14208.184;30792 B14208.226;31203 B14208.185;37929 B14208.212;38070 B14208.186;30792 B14208.233;31203 B14208.187;37929 B14208.213;38070 B14208.188;37943 B14208.227;38082 B14208.189;43684 B14208.214;43707 B14208.190;44038 B14208.248;44062 B14208.199;44345 B14208.219;44417 B14208.200;44358 B14208.230;44430 B14208.201;44607 B14208.220;44651 B14208.202;44358 B14208.235;44430 B14208.203;44607 B14208.221;44651 B14208.204;44619 B14208.231;44663 B14208.205;44705 B14208.222;44751 B14208.206"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12162 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (33381) 4194304, degreeTerms% "12162 1;12163 -1;37868 -1;43786 -1;38623 -1;43988 -1;38656 -2;44000 -2;41514 -2;44248 -2;41537 -1;44259 -1;42904 -1;44585 -1;44038 -1;44062 -1;44345 -1;44417 -1;44358 -2;44430 -2;44607 -2;44651 -2;44619 -1;44663 -1;44705 -1;44751 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12163 B14208.174;37868 B14208.236;43786 B14208.191;38623 B14208.215;43988 B14208.192;38656 B14208.228;44000 B14208.193;41514 B14208.216;44248 B14208.194;38656 B14208.237;44000 B14208.195;41514 B14208.217;44248 B14208.196;41537 B14208.229;44259 B14208.197;42904 B14208.218;44585 B14208.198;44038 B14208.248;44062 B14208.199;44345 B14208.219;44417 B14208.200;44358 B14208.230;44430 B14208.201;44607 B14208.220;44651 B14208.202;44358 B14208.235;44430 B14208.203;44607 B14208.221;44651 B14208.204;44619 B14208.231;44663 B14208.205;44705 B14208.222;44751 B14208.206"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03689 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1645489) 67108864, degreeTerms% "03689 1;03691 -1;12173 -1;14093 -1;14141 -2;15322 -2;15280 -1;15725 -1;14373 -1;15563 -1;15594 -2;15859 -2;15830 -1;15907 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03691 B14208.142;12173 B14208.249;14141 B14208.144;14141 B14208.145;15280 B14208.250;14093 B14208.147;15322 B14208.245;15322 B14208.149;15725 B14208.150;14373 B14208.251;15594 B14208.152;15594 B14208.153;15830 B14208.252;15563 B14208.155;15859 B14208.246;15859 B14208.157;15907 B14208.158"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14320
end
end
