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
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05875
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

@[expose] public section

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
