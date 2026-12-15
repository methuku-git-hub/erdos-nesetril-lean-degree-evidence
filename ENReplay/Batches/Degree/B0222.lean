module
meta import ENReplay.KernelRfl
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
public import EN.Certificate.ReplayCompact.Counts6Part008
public import EN.Certificate.ReplayDegreeMaskMoves.Rows13824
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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14400
public import ENReplay.Keys.P008
public import ENReplay.Keys.P023
public import ENReplay.Keys.P042
public import ENReplay.Keys.P057

@[expose] public section

/- ENReplay.Batches.Degree.B0222 -/
section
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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.exactTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
  apply DegreeReuse.collectedTerms
  checked_eq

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
end

/- ENReplay.Batches.Degree.B0224 -/
section
/- ENReplay.Batches.Degree.B0224 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows14336

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03689 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2816263) 67108864, degreeTerms% "03689 1;03694 -1;09422 -1;14093 -1;11663 -2;15322 -2;11920 -1;15725 -1;14198 -1;15563 -1;15332 -2;15859 -2;15729 -1;15907 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03694 B14208.142;09422 B14208.241;11663 B14208.161;11663 B14208.169;11920 B14208.162;14093 B14208.147;15322 B14208.245;15322 B14208.149;15725 B14208.150;14198 B14208.173;15332 B14208.247;15332 B14208.171;15729 B14208.166;15563 B14208.155;15859 B14208.246;15859 B14208.157;15907 B14208.158"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03689 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1467) 16777216, degreeTerms% "03689 1;03698 -1;09398 -1;14141 -1;11663 -1;15322 -1;11633 -1;15280 -1;11920 -1;15725 -1;14166 -1;15594 -1;15332 -1;15859 -1;15283 -1;15830 -1;15729 -1;15907 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03698 B14208.240;09398 B14208.159;11633 B14208.160;11663 B14208.161;11920 B14208.162;14141 B14208.144;15280 B14208.250;15322 B14208.245;15725 B14208.150;14166 B14208.163;15283 B14208.253;15332 B14208.247;15729 B14208.166;15594 B14208.152;15830 B14208.252;15859 B14208.246;15907 B14208.158"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1467) 16777216, degreeTerms% "03689 1;03698 -1;09398 -1;14141 -1;11663 -1;15322 -1;11633 -1;15280 -1;11920 -1;15725 -1;14166 -1;15594 -1;15332 -1;15859 -1;15283 -1;15830 -1;15729 -1;15907 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03689 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-460725) 67108864, degreeTerms% "03689 1;03690 -1;12219 -1;14373 -1;14198 -1;15563 -1;14166 -2;15594 -2;15332 -2;15859 -2;15283 -1;15830 -1;15729 -1;15907 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03690 B14208.142;12219 B14208.172;14166 B14208.163;14166 B14208.170;15283 B14208.253;14198 B14208.173;15332 B14208.247;15332 B14208.171;15729 B14208.166;14373 B14208.251;15594 B14208.152;15594 B14208.153;15830 B14208.252;15563 B14208.155;15859 B14208.246;15859 B14208.157;15907 B14208.158"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12168 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (2141) 16777216, degreeTerms% "12168 1;12173 -1;21598 -1;23377 -1;23384 -2;31104 -2;31111 -1;37986 -1;23429 -1;31194 -1;31201 -2;38073 -2;38078 -1;43708 -1;43787 -1;43989 -1;43997 -2;44249 -2;44256 -1;44586 -1;44065 -1;44420 -1;44429 -2;44654 -2;44660 -1;44752 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12173 B14208.174;21598 B14208.175;23377 B14208.176;23384 B14208.177;31104 B14208.178;23384 B14208.179;31104 B14208.180;31111 B14208.181;37986 B14208.182;23429 B14208.183;31194 B14208.184;31201 B14208.185;38073 B14208.186;31201 B14208.187;38073 B14208.188;38078 B14208.189;43708 B14208.190;43787 B14208.191;43989 B14208.192;43997 B14208.193;44249 B14208.194;43997 B14208.195;44249 B14208.196;44256 B14208.197;44586 B14208.198;44065 B14208.199;44420 B14208.200;44429 B14208.201;44654 B14208.202;44429 B14208.203;44654 B14208.204;44660 B14208.205;44752 B14208.206"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12168 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-219745) 33554432, degreeTerms% "12168 1;12172 -1;22618 -1;23377 -1;28970 -2;31104 -2;35867 -1;37986 -1;30784 -1;31194 -1;37933 -2;38073 -2;43685 -1;43708 -1;38627 -1;43989 -1;41505 -2;44249 -2;42899 -1;44586 -1;44348 -1;44420 -1;44610 -2;44654 -2;44706 -1;44752 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12172 B14208.174;22618 B14208.207;23377 B14208.176;28970 B14208.208;31104 B14208.178;28970 B14208.209;31104 B14208.180;35867 B14208.254;37986 B14208.182;30784 B14208.211;31194 B14208.184;37933 B14208.212;38073 B14208.186;37933 B14208.213;38073 B14208.188;43685 B14208.214;43708 B14208.190;38627 B14208.215;43989 B14208.192;41505 B14208.255;44249 B14208.194;41505 B14208.256;44249 B14208.196;42899 B14208.257;44586 B14208.198;44348 B14208.219;44420 B14208.200;44610 B14208.220;44654 B14208.202;44610 B14208.221;44654 B14208.204;44706 B14208.222;44752 B14208.206"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12168 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (519311) 67108864, degreeTerms% "12168 1;12171 -1;22625 -1;23384 -1;28970 -1;31104 -1;28962 -1;31111 -1;35867 -1;37986 -1;30790 -1;31201 -1;37933 -1;38073 -1;37939 -1;38078 -1;43685 -1;43708 -1;38620 -1;43997 -1;41505 -1;44249 -1;41496 -1;44256 -1;42899 -1;44586 -1;44357 -1;44429 -1;44610 -1;44654 -1;44616 -1;44660 -1;44706 -1;44752 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12171 B14208.223;22625 B14208.258;23384 B14208.177;28970 B14208.208;31104 B14208.178;28962 B14208.225;31111 B14208.181;35867 B14208.254;37986 B14208.182;30790 B14208.226;31201 B14208.185;37933 B14208.212;38073 B14208.186;37939 B14208.227;38078 B14208.189;43685 B14208.214;43708 B14208.190;38620 B14208.259;43997 B14208.193;41505 B14208.255;44249 B14208.194;41496 B14208.229;44256 B14208.197;42899 B14208.257;44586 B14208.198;44357 B14208.230;44429 B14208.201;44610 B14208.220;44654 B14208.202;44616 B14208.231;44660 B14208.205;44706 B14208.222;44752 B14208.206"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (519311) 67108864, degreeTerms% "12168 1;12171 -1;22625 -1;23384 -1;28970 -1;31104 -1;28962 -1;31111 -1;35867 -1;37986 -1;30790 -1;31201 -1;37933 -1;38073 -1;37939 -1;38078 -1;43685 -1;43708 -1;38620 -1;43997 -1;41505 -1;44249 -1;41496 -1;44256 -1;42899 -1;44586 -1;44357 -1;44429 -1;44610 -1;44654 -1;44616 -1;44660 -1;44706 -1;44752 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12168 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (27617) 67108864, degreeTerms% "12168 1;12170 -1;23176 -1;23429 -1;30784 -1;31194 -1;30790 -2;31201 -2;37933 -2;38073 -2;37939 -1;38078 -1;43685 -1;43708 -1;44041 -1;44065 -1;44348 -1;44420 -1;44357 -2;44429 -2;44610 -2;44654 -2;44616 -1;44660 -1;44706 -1;44752 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12170 B14208.174;23176 B14208.232;23429 B14208.183;30784 B14208.211;31194 B14208.184;30790 B14208.226;31201 B14208.185;37933 B14208.212;38073 B14208.186;30790 B14208.233;31201 B14208.187;37933 B14208.213;38073 B14208.188;37939 B14208.227;38078 B14208.189;43685 B14208.214;43708 B14208.190;44041 B14208.234;44065 B14208.199;44348 B14208.219;44420 B14208.200;44357 B14208.230;44429 B14208.201;44610 B14208.220;44654 B14208.202;44357 B14208.235;44429 B14208.203;44610 B14208.221;44654 B14208.204;44616 B14208.231;44660 B14208.205;44706 B14208.222;44752 B14208.206"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12168 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-673881) 67108864, degreeTerms% "12168 1;12169 -1;37865 -1;43787 -1;38627 -1;43989 -1;38620 -2;43997 -2;41505 -2;44249 -2;41496 -1;44256 -1;42899 -1;44586 -1;44041 -1;44065 -1;44348 -1;44420 -1;44357 -2;44429 -2;44610 -2;44654 -2;44616 -1;44660 -1;44706 -1;44752 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12169 B14208.174;37865 B14208.260;43787 B14208.191;38627 B14208.215;43989 B14208.192;38620 B14208.259;43997 B14208.193;41505 B14208.255;44249 B14208.194;38620 B14208.261;43997 B14208.195;41505 B14208.256;44249 B14208.196;41496 B14208.229;44256 B14208.197;42899 B14208.257;44586 B14208.198;44041 B14208.234;44065 B14208.199;44348 B14208.219;44420 B14208.200;44357 B14208.230;44429 B14208.201;44610 B14208.220;44654 B14208.202;44357 B14208.235;44429 B14208.203;44610 B14208.221;44654 B14208.204;44616 B14208.231;44660 B14208.205;44706 B14208.222;44752 B14208.206"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03747 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-567725) 8388608, degreeTerms% "03747 1;03748 -1;12180 -1;14100 -1;14188 -1;15328 -1;14280 -1;15356 -1;15385 -1;15769 -1;14354 -1;15551 -1;15550 -1;15855 -1;15661 -1;15872 -1;15871 -1;15926 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03748 B14208.142;12180 B14208.262;14188 B14208.163;14100 B14208.170;15328 B14208.263;14280 B14208.264;15385 B14208.165;15356 B14208.242;15769 B14208.265;14354 B14208.151;15550 B14208.152;15551 B14208.266;15855 B14208.154;15661 B14208.155;15871 B14208.156;15872 B14208.267;15926 B14208.158"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03747 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-10358743) 67108864, degreeTerms% "03747 1;03754 -1;09435 -1;14100 -1;11708 -1;15328 -1;11728 -1;15356 -1;11940 -1;15769 -1;14185 -1;15551 -1;15326 -1;15855 -1;15383 -1;15872 -1;15767 -1;15926 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03754 B14208.142;09435 B14208.268;11708 B14208.160;11728 B14208.269;11940 B14208.162;14185 B14208.145;15326 B14208.146;15383 B14208.238;15767 B14208.150;14100 B14208.170;15328 B14208.263;15356 B14208.242;15769 B14208.265;15551 B14208.266;15855 B14208.154;15872 B14208.267;15926 B14208.158"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03747 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-188967) 33554432, degreeTerms% "03747 1;03755 -1;09434 -1;14188 -1;11708 -1;15328 -1;11727 -1;15385 -1;11940 -1;15769 -1;14097 -1;15550 -1;15326 -1;15855 -1;15354 -1;15871 -1;15767 -1;15926 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03755 B14208.270;09434 B14208.159;11708 B14208.160;11727 B14208.161;11940 B14208.162;14097 B14208.144;15326 B14208.146;15354 B14208.148;15767 B14208.150;14188 B14208.163;15328 B14208.263;15385 B14208.165;15769 B14208.265;15550 B14208.152;15855 B14208.154;15871 B14208.156;15926 B14208.158"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03747 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-370389) 67108864, degreeTerms% "03747 1;03751 -1;09489 -1;14280 -1;11728 -1;15356 -1;11727 -1;15385 -1;11940 -1;15769 -1;14277 -1;15661 -1;15383 -1;15872 -1;15354 -1;15871 -1;15767 -1;15926 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03751 B14208.142;09489 B14208.241;11727 B14208.161;11728 B14208.269;11940 B14208.162;14277 B14208.147;15354 B14208.148;15383 B14208.238;15767 B14208.150;14280 B14208.264;15385 B14208.165;15356 B14208.242;15769 B14208.265;15661 B14208.155;15871 B14208.156;15872 B14208.267;15926 B14208.158"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 4), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03747 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-137971) 33554432, degreeTerms% "03747 1;03749 -1;12176 -1;14354 -1;14185 -1;15551 -1;14097 -1;15550 -1;15326 -1;15855 -1;14277 -1;15661 -1;15383 -1;15872 -1;15354 -1;15871 -1;15767 -1;15926 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03749 B14208.142;12176 B14208.143;14097 B14208.144;14185 B14208.145;15326 B14208.146;14277 B14208.147;15354 B14208.148;15383 B14208.238;15767 B14208.150;14354 B14208.151;15550 B14208.152;15551 B14208.266;15855 B14208.154;15661 B14208.155;15871 B14208.156;15872 B14208.267;15926 B14208.158"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12174 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-593985) 67108864, degreeTerms% "12174 1;12180 -1;21599 -1;23378 -1;23385 -1;31105 -1;23389 -1;31107 -1;31113 -1;37988 -1;23426 -1;31192 -1;31199 -1;38072 -1;31204 -1;38074 -1;38079 -1;43709 -1;43788 -1;43990 -1;43998 -1;44250 -1;44001 -1;44251 -1;44258 -1;44587 -1;44063 -1;44419 -1;44427 -1;44653 -1;44431 -1;44655 -1;44661 -1;44753 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12180 B14208.174;21599 B14208.175;23378 B14208.176;23385 B14208.177;31105 B14208.178;23389 B14208.179;31107 B14208.180;31113 B14208.181;37988 B14208.182;23426 B14208.183;31192 B14208.184;31199 B14208.185;38072 B14208.186;31204 B14208.187;38074 B14208.188;38079 B14208.189;43709 B14208.190;43788 B14208.191;43990 B14208.192;43998 B14208.193;44250 B14208.194;44001 B14208.195;44251 B14208.196;44258 B14208.197;44587 B14208.198;44063 B14208.199;44419 B14208.200;44427 B14208.201;44653 B14208.202;44431 B14208.203;44655 B14208.204;44661 B14208.205;44753 B14208.206"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14336
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14352

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12174 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-367569) 67108864, degreeTerms% "12174 1;12179 -1;22619 -1;23378 -1;28971 -1;31105 -1;28975 -1;31107 -1;35873 -1;37988 -1;30782 -1;31192 -1;37932 -1;38072 -1;37935 -1;38074 -1;43686 -1;43709 -1;38629 -1;43990 -1;41517 -1;44250 -1;41519 -1;44251 -1;42907 -1;44587 -1;44347 -1;44419 -1;44609 -1;44653 -1;44611 -1;44655 -1;44707 -1;44753 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12179 B14208.174;22619 B14208.207;23378 B14208.176;28971 B14208.208;31105 B14208.178;28975 B14208.209;31107 B14208.180;35873 B14208.210;37988 B14208.182;30782 B14208.211;31192 B14208.184;37932 B14208.212;38072 B14208.186;37935 B14208.213;38074 B14208.188;43686 B14208.214;43709 B14208.190;38629 B14208.215;43990 B14208.192;41517 B14208.216;44250 B14208.194;41519 B14208.217;44251 B14208.196;42907 B14208.218;44587 B14208.198;44347 B14208.219;44419 B14208.200;44609 B14208.220;44653 B14208.202;44611 B14208.221;44655 B14208.204;44707 B14208.222;44753 B14208.206"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12174 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-66817) 33554432, degreeTerms% "12174 1;12178 -1;22632 -1;23385 -1;28971 -1;31105 -1;28989 -1;31113 -1;35873 -1;37988 -1;30788 -1;31199 -1;37932 -1;38072 -1;37940 -1;38079 -1;43686 -1;43709 -1;38635 -1;43998 -1;41517 -1;44250 -1;41532 -1;44258 -1;42907 -1;44587 -1;44355 -1;44427 -1;44609 -1;44653 -1;44617 -1;44661 -1;44707 -1;44753 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12178 B14208.174;22632 B14208.224;23385 B14208.177;28971 B14208.208;31105 B14208.178;28989 B14208.225;31113 B14208.181;35873 B14208.210;37988 B14208.182;30788 B14208.226;31199 B14208.185;37932 B14208.212;38072 B14208.186;37940 B14208.227;38079 B14208.189;43686 B14208.214;43709 B14208.190;38635 B14208.228;43998 B14208.193;41517 B14208.216;44250 B14208.194;41532 B14208.229;44258 B14208.197;42907 B14208.218;44587 B14208.198;44355 B14208.230;44427 B14208.201;44609 B14208.220;44653 B14208.202;44617 B14208.231;44661 B14208.205;44707 B14208.222;44753 B14208.206"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12174 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-330089) 33554432, degreeTerms% "12174 1;12177 -1;22646 -1;23389 -1;28975 -1;31107 -1;28989 -1;31113 -1;35873 -1;37988 -1;30793 -1;31204 -1;37935 -1;38074 -1;37940 -1;38079 -1;43686 -1;43709 -1;38658 -1;44001 -1;41519 -1;44251 -1;41532 -1;44258 -1;42907 -1;44587 -1;44359 -1;44431 -1;44611 -1;44655 -1;44617 -1;44661 -1;44707 -1;44753 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12177 B14208.174;22646 B14208.244;23389 B14208.179;28975 B14208.209;31107 B14208.180;28989 B14208.225;31113 B14208.181;35873 B14208.210;37988 B14208.182;30793 B14208.233;31204 B14208.187;37935 B14208.213;38074 B14208.188;37940 B14208.227;38079 B14208.189;43686 B14208.214;43709 B14208.190;38658 B14208.237;44001 B14208.195;41519 B14208.217;44251 B14208.196;41532 B14208.229;44258 B14208.197;42907 B14208.218;44587 B14208.198;44359 B14208.235;44431 B14208.203;44611 B14208.221;44655 B14208.204;44617 B14208.231;44661 B14208.205;44707 B14208.222;44753 B14208.206"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12174 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-10703) 4194304, degreeTerms% "12174 1;12176 -1;23173 -1;23426 -1;30782 -1;31192 -1;30788 -1;31199 -1;37932 -1;38072 -1;30793 -1;31204 -1;37935 -1;38074 -1;37940 -1;38079 -1;43686 -1;43709 -1;44039 -1;44063 -1;44347 -1;44419 -1;44355 -1;44427 -1;44609 -1;44653 -1;44359 -1;44431 -1;44611 -1;44655 -1;44617 -1;44661 -1;44707 -1;44753 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12176 B14208.174;23173 B14208.232;23426 B14208.183;30782 B14208.211;31192 B14208.184;30788 B14208.226;31199 B14208.185;37932 B14208.212;38072 B14208.186;30793 B14208.233;31204 B14208.187;37935 B14208.213;38074 B14208.188;37940 B14208.227;38079 B14208.189;43686 B14208.214;43709 B14208.190;44039 B14208.271;44063 B14208.199;44347 B14208.219;44419 B14208.200;44355 B14208.230;44427 B14208.201;44609 B14208.220;44653 B14208.202;44359 B14208.235;44431 B14208.203;44611 B14208.221;44655 B14208.204;44617 B14208.231;44661 B14208.205;44707 B14208.222;44753 B14208.206"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12174 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-308937) 33554432, degreeTerms% "12174 1;12175 -1;37870 -1;43788 -1;38629 -1;43990 -1;38635 -1;43998 -1;41517 -1;44250 -1;38658 -1;44001 -1;41519 -1;44251 -1;41532 -1;44258 -1;42907 -1;44587 -1;44039 -1;44063 -1;44347 -1;44419 -1;44355 -1;44427 -1;44609 -1;44653 -1;44359 -1;44431 -1;44611 -1;44655 -1;44617 -1;44661 -1;44707 -1;44753 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12175 B14208.174;37870 B14208.236;43788 B14208.191;38629 B14208.215;43990 B14208.192;38635 B14208.228;43998 B14208.193;41517 B14208.216;44250 B14208.194;38658 B14208.237;44001 B14208.195;41519 B14208.217;44251 B14208.196;41532 B14208.229;44258 B14208.197;42907 B14208.218;44587 B14208.198;44039 B14208.271;44063 B14208.199;44347 B14208.219;44419 B14208.200;44355 B14208.230;44427 B14208.201;44609 B14208.220;44653 B14208.202;44359 B14208.235;44431 B14208.203;44611 B14208.221;44655 B14208.204;44617 B14208.231;44661 B14208.205;44707 B14208.222;44753 B14208.206"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12181 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1599487) 67108864, degreeTerms% "12181 1;12185 -1;21600 -1;23397 -3;31123 -3;37994 -1;23435 -1;31215 -3;38084 -3;43710 -1;43776 -1;44002 -3;44260 -3;44588 -1;44066 -1;44433 -3;44664 -3;44754 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12185 B14208.174;21600 B14208.175;23397 B14208.176;23397 B14208.177;31123 B14208.178;23397 B14208.179;31123 B14208.180;31123 B14208.181;37994 B14208.182;23435 B14208.183;31215 B14208.184;31215 B14208.185;38084 B14208.186;31215 B14208.187;38084 B14208.188;38084 B14208.189;43710 B14208.190;43776 B14208.191;44002 B14208.192;44002 B14208.193;44260 B14208.194;44002 B14208.195;44260 B14208.196;44260 B14208.197;44588 B14208.198;44066 B14208.199;44433 B14208.200;44433 B14208.201;44664 B14208.202;44433 B14208.203;44664 B14208.204;44664 B14208.205;44754 B14208.206"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12181 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (1169) 8388608, degreeTerms% "12181 1;12184 -1;22647 -1;23397 -1;29000 -2;31123 -2;35880 -1;37994 -1;30796 -1;31215 -1;37945 -2;38084 -2;43688 -1;43710 -1;38643 -1;44002 -1;41543 -2;44260 -2;42913 -1;44588 -1;44361 -1;44433 -1;44620 -2;44664 -2;44708 -1;44754 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12184 B14208.272;22647 B14208.207;23397 B14208.176;29000 B14208.208;31123 B14208.178;29000 B14208.209;31123 B14208.180;35880 B14208.210;37994 B14208.182;30796 B14208.211;31215 B14208.184;37945 B14208.212;38084 B14208.186;37945 B14208.213;38084 B14208.188;43688 B14208.214;43710 B14208.190;38643 B14208.215;44002 B14208.192;41543 B14208.216;44260 B14208.194;41543 B14208.217;44260 B14208.196;42913 B14208.218;44588 B14208.198;44361 B14208.219;44433 B14208.200;44620 B14208.220;44664 B14208.202;44620 B14208.221;44664 B14208.204;44708 B14208.222;44754 B14208.206"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (1169) 8388608, degreeTerms% "12181 1;12184 -1;22647 -1;23397 -1;29000 -2;31123 -2;35880 -1;37994 -1;30796 -1;31215 -1;37945 -2;38084 -2;43688 -1;43710 -1;38643 -1;44002 -1;41543 -2;44260 -2;42913 -1;44588 -1;44361 -1;44433 -1;44620 -2;44664 -2;44708 -1;44754 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def row8 : WeightedRow := ⟨mkRat (1169) 8388608, degreeTerms% "12181 1;12184 -1;22647 -1;23397 -1;29000 -2;31123 -2;35880 -1;37994 -1;30796 -1;31215 -1;37945 -2;38084 -2;43688 -1;43710 -1;38643 -1;44002 -1;41543 -2;44260 -2;42913 -1;44588 -1;44361 -1;44433 -1;44620 -2;44664 -2;44708 -1;44754 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12181 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1179151) 67108864, degreeTerms% "12181 1;12183 -1;23177 -1;23435 -1;30796 -3;31215 -3;37945 -3;38084 -3;43688 -1;43710 -1;44042 -1;44066 -1;44361 -3;44433 -3;44620 -3;44664 -3;44708 -1;44754 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12183 B14208.174;23177 B14208.232;23435 B14208.183;30796 B14208.211;31215 B14208.184;30796 B14208.226;31215 B14208.185;37945 B14208.212;38084 B14208.186;30796 B14208.233;31215 B14208.187;37945 B14208.213;38084 B14208.188;37945 B14208.227;38084 B14208.189;43688 B14208.214;43710 B14208.190;44042 B14208.234;44066 B14208.199;44361 B14208.219;44433 B14208.200;44361 B14208.230;44433 B14208.201;44620 B14208.220;44664 B14208.202;44361 B14208.235;44433 B14208.203;44620 B14208.221;44664 B14208.204;44620 B14208.231;44664 B14208.205;44708 B14208.222;44754 B14208.206"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12181 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-198573) 8388608, degreeTerms% "12181 1;12182 -1;37852 -1;43776 -1;38643 -3;44002 -3;41543 -3;44260 -3;42913 -1;44588 -1;44042 -1;44066 -1;44361 -3;44433 -3;44620 -3;44664 -3;44708 -1;44754 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12182 B14208.174;37852 B14208.236;43776 B14208.191;38643 B14208.215;44002 B14208.192;38643 B14208.228;44002 B14208.193;41543 B14208.216;44260 B14208.194;38643 B14208.237;44002 B14208.195;41543 B14208.217;44260 B14208.196;41543 B14208.229;44260 B14208.197;42913 B14208.218;44588 B14208.198;44042 B14208.234;44066 B14208.199;44361 B14208.219;44433 B14208.200;44361 B14208.230;44433 B14208.201;44620 B14208.220;44664 B14208.202;44361 B14208.235;44433 B14208.203;44620 B14208.221;44664 B14208.204;44620 B14208.231;44664 B14208.205;44708 B14208.222;44754 B14208.206"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12186 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-772431) 67108864, degreeTerms% "12186 1;12191 -1;21602 -1;23398 -2;31124 -1;23401 -1;31125 -2;37995 -1;23438 -1;31217 -2;38085 -1;31221 -1;38087 -2;43711 -1;43780 -1;44005 -2;44263 -1;44007 -1;44264 -2;44590 -1;44070 -1;44438 -2;44666 -1;44440 -1;44668 -2;44755 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12191 B14208.174;21602 B14208.175;23398 B14208.176;23398 B14208.177;31124 B14208.178;23401 B14208.179;31125 B14208.180;31125 B14208.181;37995 B14208.182;23438 B14208.183;31217 B14208.184;31217 B14208.185;38085 B14208.186;31221 B14208.187;38087 B14208.188;38087 B14208.189;43711 B14208.190;43780 B14208.191;44005 B14208.192;44005 B14208.193;44263 B14208.194;44007 B14208.195;44264 B14208.196;44264 B14208.197;44590 B14208.198;44070 B14208.199;44438 B14208.200;44438 B14208.201;44666 B14208.202;44440 B14208.203;44668 B14208.204;44668 B14208.205;44755 B14208.206"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12186 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (2221) 33554432, degreeTerms% "12186 1;12190 -1;22626 -1;23398 -1;28963 -1;31124 -1;28983 -1;31125 -1;35869 -1;37995 -1;30798 -1;31217 -1;37946 -1;38085 -1;37948 -1;38087 -1;43689 -1;43711 -1;38615 -1;44005 -1;41498 -1;44263 -1;41510 -1;44264 -1;42901 -1;44590 -1;44366 -1;44438 -1;44622 -1;44666 -1;44624 -1;44668 -1;44709 -1;44755 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12190 B14208.243;22626 B14208.207;23398 B14208.176;28963 B14208.208;31124 B14208.178;28983 B14208.209;31125 B14208.180;35869 B14208.210;37995 B14208.182;30798 B14208.211;31217 B14208.184;37946 B14208.212;38085 B14208.186;37948 B14208.213;38087 B14208.188;43689 B14208.214;43711 B14208.190;38615 B14208.215;44005 B14208.192;41498 B14208.216;44263 B14208.194;41510 B14208.217;44264 B14208.196;42901 B14208.218;44590 B14208.198;44366 B14208.219;44438 B14208.200;44622 B14208.220;44666 B14208.202;44624 B14208.221;44668 B14208.204;44709 B14208.222;44755 B14208.206"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (2221) 33554432, degreeTerms% "12186 1;12190 -1;22626 -1;23398 -1;28963 -1;31124 -1;28983 -1;31125 -1;35869 -1;37995 -1;30798 -1;31217 -1;37946 -1;38085 -1;37948 -1;38087 -1;43689 -1;43711 -1;38615 -1;44005 -1;41498 -1;44263 -1;41510 -1;44264 -1;42901 -1;44590 -1;44366 -1;44438 -1;44622 -1;44666 -1;44624 -1;44668 -1;44709 -1;44755 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12186 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (255747) 67108864, degreeTerms% "12186 1;12189 -1;22648 -1;23401 -1;28983 -2;31125 -2;35869 -1;37995 -1;30802 -1;31221 -1;37948 -2;38087 -2;43689 -1;43711 -1;38645 -1;44007 -1;41510 -2;44264 -2;42901 -1;44590 -1;44368 -1;44440 -1;44624 -2;44668 -2;44709 -1;44755 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12189 B14208.174;22648 B14208.244;23401 B14208.179;28983 B14208.209;31125 B14208.180;28983 B14208.225;31125 B14208.181;35869 B14208.210;37995 B14208.182;30802 B14208.233;31221 B14208.187;37948 B14208.213;38087 B14208.188;37948 B14208.227;38087 B14208.189;43689 B14208.214;43711 B14208.190;38645 B14208.237;44007 B14208.195;41510 B14208.217;44264 B14208.196;41510 B14208.229;44264 B14208.197;42901 B14208.218;44590 B14208.198;44368 B14208.235;44440 B14208.203;44624 B14208.221;44668 B14208.204;44624 B14208.231;44668 B14208.205;44709 B14208.222;44755 B14208.206"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12186 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (10805) 4194304, degreeTerms% "12186 1;12188 -1;23179 -1;23438 -1;30798 -2;31217 -2;37946 -1;38085 -1;30802 -1;31221 -1;37948 -2;38087 -2;43689 -1;43711 -1;44045 -1;44070 -1;44366 -2;44438 -2;44622 -1;44666 -1;44368 -1;44440 -1;44624 -2;44668 -2;44709 -1;44755 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12188 B14208.174;23179 B14208.232;23438 B14208.183;30798 B14208.211;31217 B14208.184;30798 B14208.226;31217 B14208.185;37946 B14208.212;38085 B14208.186;30802 B14208.233;31221 B14208.187;37948 B14208.213;38087 B14208.188;37948 B14208.227;38087 B14208.189;43689 B14208.214;43711 B14208.190;44045 B14208.234;44070 B14208.199;44366 B14208.219;44438 B14208.200;44366 B14208.230;44438 B14208.201;44622 B14208.220;44666 B14208.202;44368 B14208.235;44440 B14208.203;44624 B14208.221;44668 B14208.204;44624 B14208.231;44668 B14208.205;44709 B14208.222;44755 B14208.206"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14352
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14368

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12186 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-624185) 67108864, degreeTerms% "12186 1;12187 -1;37854 -1;43780 -1;38615 -2;44005 -2;41498 -1;44263 -1;38645 -1;44007 -1;41510 -2;44264 -2;42901 -1;44590 -1;44045 -1;44070 -1;44366 -2;44438 -2;44622 -1;44666 -1;44368 -1;44440 -1;44624 -2;44668 -2;44709 -1;44755 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12187 B14208.174;37854 B14208.236;43780 B14208.191;38615 B14208.215;44005 B14208.192;38615 B14208.228;44005 B14208.193;41498 B14208.216;44263 B14208.194;38645 B14208.237;44007 B14208.195;41510 B14208.217;44264 B14208.196;41510 B14208.229;44264 B14208.197;42901 B14208.218;44590 B14208.198;44045 B14208.234;44070 B14208.199;44366 B14208.219;44438 B14208.200;44366 B14208.230;44438 B14208.201;44622 B14208.220;44666 B14208.202;44368 B14208.235;44440 B14208.203;44624 B14208.221;44668 B14208.204;44624 B14208.231;44668 B14208.205;44709 B14208.222;44755 B14208.206"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12192 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-224675) 33554432, degreeTerms% "12192 1;12197 -1;21603 -1;23399 -1;23402 -2;31126 -2;31128 -1;37997 -1;23436 -1;31216 -1;31219 -2;38086 -2;38088 -1;43712 -1;43781 -1;44006 -1;44008 -2;44265 -2;44266 -1;44591 -1;44069 -1;44437 -1;44439 -2;44667 -2;44669 -1;44756 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12197 B14208.174;21603 B14208.175;23399 B14208.176;23402 B14208.177;31126 B14208.178;23402 B14208.179;31126 B14208.180;31128 B14208.181;37997 B14208.182;23436 B14208.183;31216 B14208.184;31219 B14208.185;38086 B14208.186;31219 B14208.187;38086 B14208.188;38088 B14208.189;43712 B14208.190;43781 B14208.191;44006 B14208.192;44008 B14208.193;44265 B14208.194;44008 B14208.195;44265 B14208.196;44266 B14208.197;44591 B14208.198;44069 B14208.199;44437 B14208.200;44439 B14208.201;44667 B14208.202;44439 B14208.203;44667 B14208.204;44669 B14208.205;44756 B14208.206"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12192 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1059649) 67108864, degreeTerms% "12192 1;12196 -1;22633 -1;23399 -1;28990 -2;31126 -2;35879 -1;37997 -1;30797 -1;31216 -1;37947 -2;38086 -2;43690 -1;43712 -1;38632 -1;44006 -1;41534 -2;44265 -2;42912 -1;44591 -1;44365 -1;44437 -1;44623 -2;44667 -2;44710 -1;44756 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12196 B14208.174;22633 B14208.207;23399 B14208.176;28990 B14208.208;31126 B14208.178;28990 B14208.209;31126 B14208.180;35879 B14208.210;37997 B14208.182;30797 B14208.211;31216 B14208.184;37947 B14208.212;38086 B14208.186;37947 B14208.213;38086 B14208.188;43690 B14208.214;43712 B14208.190;38632 B14208.215;44006 B14208.192;41534 B14208.216;44265 B14208.194;41534 B14208.217;44265 B14208.196;42912 B14208.218;44591 B14208.198;44365 B14208.219;44437 B14208.200;44623 B14208.220;44667 B14208.202;44623 B14208.221;44667 B14208.204;44710 B14208.222;44756 B14208.206"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12192 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-446357) 33554432, degreeTerms% "12192 1;12195 -1;22649 -1;23402 -1;28990 -1;31126 -1;29001 -1;31128 -1;35879 -1;37997 -1;30800 -1;31219 -1;37947 -1;38086 -1;37950 -1;38088 -1;43690 -1;43712 -1;38647 -1;44008 -1;41534 -1;44265 -1;41541 -1;44266 -1;42912 -1;44591 -1;44367 -1;44439 -1;44623 -1;44667 -1;44625 -1;44669 -1;44710 -1;44756 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12195 B14208.223;22649 B14208.224;23402 B14208.177;28990 B14208.208;31126 B14208.178;29001 B14208.225;31128 B14208.181;35879 B14208.210;37997 B14208.182;30800 B14208.226;31219 B14208.185;37947 B14208.212;38086 B14208.186;37950 B14208.227;38088 B14208.189;43690 B14208.214;43712 B14208.190;38647 B14208.228;44008 B14208.193;41534 B14208.216;44265 B14208.194;41541 B14208.229;44266 B14208.197;42912 B14208.218;44591 B14208.198;44367 B14208.230;44439 B14208.201;44623 B14208.220;44667 B14208.202;44625 B14208.231;44669 B14208.205;44710 B14208.222;44756 B14208.206"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-446357) 33554432, degreeTerms% "12192 1;12195 -1;22649 -1;23402 -1;28990 -1;31126 -1;29001 -1;31128 -1;35879 -1;37997 -1;30800 -1;31219 -1;37947 -1;38086 -1;37950 -1;38088 -1;43690 -1;43712 -1;38647 -1;44008 -1;41534 -1;44265 -1;41541 -1;44266 -1;42912 -1;44591 -1;44367 -1;44439 -1;44623 -1;44667 -1;44625 -1;44669 -1;44710 -1;44756 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12192 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-59551) 16777216, degreeTerms% "12192 1;12194 -1;23174 -1;23436 -1;30797 -1;31216 -1;30800 -2;31219 -2;37947 -2;38086 -2;37950 -1;38088 -1;43690 -1;43712 -1;44036 -1;44069 -1;44365 -1;44437 -1;44367 -2;44439 -2;44623 -2;44667 -2;44625 -1;44669 -1;44710 -1;44756 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12194 B14208.174;23174 B14208.273;23436 B14208.183;30797 B14208.211;31216 B14208.184;30800 B14208.226;31219 B14208.185;37947 B14208.212;38086 B14208.186;30800 B14208.233;31219 B14208.187;37947 B14208.213;38086 B14208.188;37950 B14208.227;38088 B14208.189;43690 B14208.214;43712 B14208.190;44036 B14208.248;44069 B14208.199;44365 B14208.219;44437 B14208.200;44367 B14208.230;44439 B14208.201;44623 B14208.220;44667 B14208.202;44367 B14208.235;44439 B14208.203;44623 B14208.221;44667 B14208.204;44625 B14208.231;44669 B14208.205;44710 B14208.222;44756 B14208.206"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12192 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (151253) 67108864, degreeTerms% "12192 1;12193 -1;37856 -1;43781 -1;38632 -1;44006 -1;38647 -2;44008 -2;41534 -2;44265 -2;41541 -1;44266 -1;42912 -1;44591 -1;44036 -1;44069 -1;44365 -1;44437 -1;44367 -2;44439 -2;44623 -2;44667 -2;44625 -1;44669 -1;44710 -1;44756 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12193 B14208.174;37856 B14208.236;43781 B14208.191;38632 B14208.215;44006 B14208.192;38647 B14208.228;44008 B14208.193;41534 B14208.216;44265 B14208.194;38647 B14208.237;44008 B14208.195;41534 B14208.217;44265 B14208.196;41541 B14208.229;44266 B14208.197;42912 B14208.218;44591 B14208.198;44036 B14208.248;44069 B14208.199;44365 B14208.219;44437 B14208.200;44367 B14208.230;44439 B14208.201;44623 B14208.220;44667 B14208.202;44367 B14208.235;44439 B14208.203;44623 B14208.221;44667 B14208.204;44625 B14208.231;44669 B14208.205;44710 B14208.222;44756 B14208.206"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03642 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-197817) 33554432, degreeTerms% "03642 1;03643 -1;12203 -1;14107 -2;15262 -1;14305 -1;15291 -2;15701 -1;14393 -1;15569 -2;15820 -1;15697 -1;15833 -2;15888 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03643 B14208.142;12203 B14208.172;14107 B14208.163;14107 B14208.170;15262 B14208.253;14305 B14208.173;15291 B14208.247;15291 B14208.171;15701 B14208.274;14393 B14208.151;15569 B14208.152;15569 B14208.153;15820 B14208.252;15697 B14208.155;15833 B14208.246;15833 B14208.157;15888 B14208.158"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03642 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-294527) 67108864, degreeTerms% "03642 1;03649 -1;09360 -1;14107 -1;11608 -1;15262 -1;11638 -1;15291 -1;11905 -1;15701 -1;14104 -1;15569 -1;15261 -1;15820 -1;15289 -1;15833 -1;15700 -1;15888 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03649 B14208.240;09360 B14208.159;11608 B14208.160;11638 B14208.161;11905 B14208.275;14104 B14208.144;15261 B14208.250;15289 B14208.245;15700 B14208.150;14107 B14208.163;15262 B14208.253;15291 B14208.247;15701 B14208.274;15569 B14208.152;15820 B14208.252;15833 B14208.246;15888 B14208.158"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-294527) 67108864, degreeTerms% "03642 1;03649 -1;09360 -1;14107 -1;11608 -1;15262 -1;11638 -1;15291 -1;11905 -1;15701 -1;14104 -1;15569 -1;15261 -1;15820 -1;15289 -1;15833 -1;15700 -1;15888 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03642 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-723657) 67108864, degreeTerms% "03642 1;03646 -1;09458 -1;14305 -1;11638 -2;15291 -2;11905 -1;15701 -1;14303 -1;15697 -1;15289 -2;15833 -2;15700 -1;15888 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03646 B14208.142;09458 B14208.241;11638 B14208.161;11638 B14208.169;11905 B14208.275;14303 B14208.147;15289 B14208.245;15289 B14208.149;15700 B14208.150;14305 B14208.173;15291 B14208.247;15291 B14208.171;15701 B14208.274;15697 B14208.155;15833 B14208.246;15833 B14208.157;15888 B14208.158"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03642 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-110735) 33554432, degreeTerms% "03642 1;03644 -1;12200 -1;14393 -1;14104 -2;15569 -2;15261 -1;15820 -1;14303 -1;15697 -1;15289 -2;15833 -2;15700 -1;15888 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03644 B14208.142;12200 B14208.143;14104 B14208.144;14104 B14208.145;15261 B14208.250;14303 B14208.147;15289 B14208.245;15289 B14208.149;15700 B14208.150;14393 B14208.151;15569 B14208.152;15569 B14208.153;15820 B14208.252;15697 B14208.155;15833 B14208.246;15833 B14208.157;15888 B14208.158"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12198 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-214933) 33554432, degreeTerms% "12198 1;12203 -1;21604 -1;23403 -2;31129 -1;23417 -1;31134 -2;37998 -1;23446 -1;31228 -2;38089 -1;31245 -1;38098 -2;43713 -1;43792 -1;44020 -2;44281 -1;44029 -1;44285 -2;44592 -1;44082 -1;44463 -2;44670 -1;44471 -1;44673 -2;44757 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12203 B14208.174;21604 B14208.175;23403 B14208.176;23403 B14208.177;31129 B14208.178;23417 B14208.179;31134 B14208.180;31134 B14208.181;37998 B14208.182;23446 B14208.183;31228 B14208.184;31228 B14208.185;38089 B14208.186;31245 B14208.187;38098 B14208.188;38098 B14208.189;43713 B14208.190;43792 B14208.191;44020 B14208.192;44020 B14208.193;44281 B14208.194;44029 B14208.195;44285 B14208.196;44285 B14208.197;44592 B14208.198;44082 B14208.199;44463 B14208.200;44463 B14208.201;44670 B14208.202;44471 B14208.203;44673 B14208.276;44673 B14208.277;44757 B14208.206"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12198 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-123805) 16777216, degreeTerms% "12198 1;12202 -1;22620 -1;23403 -1;28957 -1;31129 -1;28976 -1;31134 -1;35863 -1;37998 -1;30809 -1;31228 -1;37952 -1;38089 -1;37966 -1;38098 -1;43692 -1;43713 -1;38610 -1;44020 -1;41491 -1;44281 -1;41500 -1;44285 -1;42895 -1;44592 -1;44391 -1;44463 -1;44626 -1;44670 -1;44629 -1;44673 -1;44711 -1;44757 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12202 B14208.243;22620 B14208.207;23403 B14208.176;28957 B14208.208;31129 B14208.178;28976 B14208.209;31134 B14208.180;35863 B14208.210;37998 B14208.182;30809 B14208.211;31228 B14208.184;37952 B14208.212;38089 B14208.186;37966 B14208.213;38098 B14208.188;43692 B14208.214;43713 B14208.190;38610 B14208.215;44020 B14208.192;41491 B14208.216;44281 B14208.194;41500 B14208.217;44285 B14208.196;42895 B14208.218;44592 B14208.198;44391 B14208.219;44463 B14208.200;44626 B14208.220;44670 B14208.202;44629 B14208.278;44673 B14208.276;44711 B14208.222;44757 B14208.206"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-123805) 16777216, degreeTerms% "12198 1;12202 -1;22620 -1;23403 -1;28957 -1;31129 -1;28976 -1;31134 -1;35863 -1;37998 -1;30809 -1;31228 -1;37952 -1;38089 -1;37966 -1;38098 -1;43692 -1;43713 -1;38610 -1;44020 -1;41491 -1;44281 -1;41500 -1;44285 -1;42895 -1;44592 -1;44391 -1;44463 -1;44626 -1;44670 -1;44629 -1;44673 -1;44711 -1;44757 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12198 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-138705) 33554432, degreeTerms% "12198 1;12201 -1;22650 -1;23417 -1;28976 -2;31134 -2;35863 -1;37998 -1;30826 -1;31245 -1;37966 -2;38098 -2;43692 -1;43713 -1;38652 -1;44029 -1;41500 -2;44285 -2;42895 -1;44592 -1;44399 -1;44471 -1;44629 -2;44673 -2;44711 -1;44757 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12201 B14208.174;22650 B14208.244;23417 B14208.179;28976 B14208.209;31134 B14208.180;28976 B14208.225;31134 B14208.181;35863 B14208.210;37998 B14208.182;30826 B14208.233;31245 B14208.187;37966 B14208.213;38098 B14208.188;37966 B14208.227;38098 B14208.189;43692 B14208.214;43713 B14208.190;38652 B14208.237;44029 B14208.195;41500 B14208.217;44285 B14208.196;41500 B14208.229;44285 B14208.197;42895 B14208.218;44592 B14208.198;44399 B14208.235;44471 B14208.203;44629 B14208.278;44673 B14208.276;44629 B14208.279;44673 B14208.277;44711 B14208.222;44757 B14208.206"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14368
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14384

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12198 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-543689) 67108864, degreeTerms% "12198 1;12200 -1;23180 -1;23446 -1;30809 -2;31228 -2;37952 -1;38089 -1;30826 -1;31245 -1;37966 -2;38098 -2;43692 -1;43713 -1;44048 -1;44082 -1;44391 -2;44463 -2;44626 -1;44670 -1;44399 -1;44471 -1;44629 -2;44673 -2;44711 -1;44757 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12200 B14208.174;23180 B14208.232;23446 B14208.183;30809 B14208.211;31228 B14208.184;30809 B14208.226;31228 B14208.185;37952 B14208.212;38089 B14208.186;30826 B14208.233;31245 B14208.187;37966 B14208.213;38098 B14208.188;37966 B14208.227;38098 B14208.189;43692 B14208.214;43713 B14208.190;44048 B14208.248;44082 B14208.199;44391 B14208.219;44463 B14208.200;44391 B14208.230;44463 B14208.201;44626 B14208.220;44670 B14208.202;44399 B14208.235;44471 B14208.203;44629 B14208.278;44673 B14208.276;44629 B14208.279;44673 B14208.277;44711 B14208.222;44757 B14208.206"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12198 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1670155) 67108864, degreeTerms% "12198 1;12199 -1;37861 -1;43792 -1;38610 -2;44020 -2;41491 -1;44281 -1;38652 -1;44029 -1;41500 -2;44285 -2;42895 -1;44592 -1;44048 -1;44082 -1;44391 -2;44463 -2;44626 -1;44670 -1;44399 -1;44471 -1;44629 -2;44673 -2;44711 -1;44757 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12199 B14208.174;37861 B14208.236;43792 B14208.191;38610 B14208.215;44020 B14208.192;38610 B14208.228;44020 B14208.193;41491 B14208.216;44281 B14208.194;38652 B14208.237;44029 B14208.195;41500 B14208.217;44285 B14208.196;41500 B14208.229;44285 B14208.197;42895 B14208.218;44592 B14208.198;44048 B14208.248;44082 B14208.199;44391 B14208.219;44463 B14208.200;44391 B14208.230;44463 B14208.201;44626 B14208.220;44670 B14208.202;44399 B14208.235;44471 B14208.203;44629 B14208.278;44673 B14208.276;44629 B14208.279;44673 B14208.277;44711 B14208.222;44757 B14208.206"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03654 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-660833) 67108864, degreeTerms% "03654 1;03655 -1;12209 -1;14113 -1;14155 -2;15267 -2;15317 -1;15706 -1;14398 -1;15574 -1;15607 -2;15823 -2;15849 -1;15892 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03655 B14208.142;12209 B14208.172;14113 B14208.163;14155 B14208.170;15267 B14208.253;14155 B14208.173;15267 B14208.247;15317 B14208.171;15706 B14208.274;14398 B14208.151;15574 B14208.152;15607 B14208.153;15823 B14208.252;15607 B14208.155;15823 B14208.246;15849 B14208.157;15892 B14208.158"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03654 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-109701) 16777216, degreeTerms% "03654 1;03662 -1;09366 -1;14113 -1;11613 -2;15267 -2;11909 -1;15706 -1;14111 -1;15574 -1;15265 -2;15823 -2;15705 -1;15892 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03662 B14208.142;09366 B14208.159;11613 B14208.160;11613 B14208.161;11909 B14208.275;14111 B14208.144;15265 B14208.250;15265 B14208.245;15705 B14208.150;14113 B14208.163;15267 B14208.253;15267 B14208.247;15706 B14208.274;15574 B14208.152;15823 B14208.252;15823 B14208.246;15892 B14208.158"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03654 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1072061) 67108864, degreeTerms% "03654 1;03658 -1;09384 -1;14155 -1;11613 -1;15267 -1;11657 -1;15317 -1;11909 -1;15706 -1;14152 -1;15607 -1;15265 -1;15823 -1;15315 -1;15849 -1;15705 -1;15892 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03658 B14208.167;09384 B14208.168;11613 B14208.160;11657 B14208.169;11909 B14208.275;14152 B14208.145;15265 B14208.250;15315 B14208.149;15705 B14208.150;14155 B14208.170;15267 B14208.253;15317 B14208.171;15706 B14208.274;15607 B14208.153;15823 B14208.252;15849 B14208.157;15892 B14208.158"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1072061) 67108864, degreeTerms% "03654 1;03658 -1;09384 -1;14155 -1;11613 -1;15267 -1;11657 -1;15317 -1;11909 -1;15706 -1;14152 -1;15607 -1;15265 -1;15823 -1;15315 -1;15849 -1;15705 -1;15892 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03654 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-81763) 4194304, degreeTerms% "03654 1;03656 -1;12206 -1;14398 -1;14111 -1;15574 -1;14152 -2;15607 -2;15265 -2;15823 -2;15315 -1;15849 -1;15705 -1;15892 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03656 B14208.142;12206 B14208.143;14111 B14208.144;14152 B14208.145;15265 B14208.250;14152 B14208.147;15265 B14208.245;15315 B14208.149;15705 B14208.150;14398 B14208.151;15574 B14208.152;15607 B14208.153;15823 B14208.252;15607 B14208.155;15823 B14208.246;15849 B14208.157;15892 B14208.158"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12204 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-133581) 16777216, degreeTerms% "12204 1;12209 -1;21605 -1;23404 -1;23407 -2;31130 -2;31137 -1;37999 -1;23447 -1;31229 -1;31234 -2;38091 -2;38100 -1;43714 -1;43793 -1;44021 -1;44023 -2;44282 -2;44287 -1;44593 -1;44083 -1;44464 -1;44467 -2;44671 -2;44675 -1;44758 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12209 B14208.174;21605 B14208.175;23404 B14208.176;23407 B14208.177;31130 B14208.178;23407 B14208.179;31130 B14208.180;31137 B14208.181;37999 B14208.182;23447 B14208.183;31229 B14208.184;31234 B14208.185;38091 B14208.186;31234 B14208.187;38091 B14208.188;38100 B14208.189;43714 B14208.190;43793 B14208.191;44021 B14208.192;44023 B14208.193;44282 B14208.194;44023 B14208.195;44282 B14208.196;44287 B14208.197;44593 B14208.198;44083 B14208.199;44464 B14208.200;44467 B14208.201;44671 B14208.280;44467 B14208.203;44671 B14208.276;44675 B14208.277;44758 B14208.206"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12204 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-12633) 33554432, degreeTerms% "12204 1;12208 -1;22621 -1;23404 -1;28959 -2;31130 -2;35864 -1;37999 -1;30810 -1;31229 -1;37954 -2;38091 -2;43693 -1;43714 -1;38611 -1;44021 -1;41492 -2;44282 -2;42896 -1;44593 -1;44392 -1;44464 -1;44627 -2;44671 -2;44712 -1;44758 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12208 B14208.174;22621 B14208.207;23404 B14208.176;28959 B14208.208;31130 B14208.178;28959 B14208.209;31130 B14208.180;35864 B14208.210;37999 B14208.182;30810 B14208.211;31229 B14208.184;37954 B14208.212;38091 B14208.186;37954 B14208.213;38091 B14208.188;43693 B14208.214;43714 B14208.190;38611 B14208.215;44021 B14208.192;41492 B14208.216;44282 B14208.194;41492 B14208.217;44282 B14208.196;42896 B14208.218;44593 B14208.198;44392 B14208.219;44464 B14208.200;44627 B14208.281;44671 B14208.280;44627 B14208.278;44671 B14208.276;44712 B14208.222;44758 B14208.206"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12204 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (49225) 8388608, degreeTerms% "12204 1;12207 -1;22627 -1;23407 -1;28959 -1;31130 -1;28979 -1;31137 -1;35864 -1;37999 -1;30815 -1;31234 -1;37954 -1;38091 -1;37968 -1;38100 -1;43693 -1;43714 -1;38617 -1;44023 -1;41492 -1;44282 -1;41504 -1;44287 -1;42896 -1;44593 -1;44395 -1;44467 -1;44627 -1;44671 -1;44631 -1;44675 -1;44712 -1;44758 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12207 B14208.223;22627 B14208.224;23407 B14208.177;28959 B14208.208;31130 B14208.178;28979 B14208.225;31137 B14208.181;35864 B14208.210;37999 B14208.182;30815 B14208.226;31234 B14208.185;37954 B14208.212;38091 B14208.186;37968 B14208.227;38100 B14208.189;43693 B14208.214;43714 B14208.190;38617 B14208.228;44023 B14208.193;41492 B14208.216;44282 B14208.194;41504 B14208.229;44287 B14208.197;42896 B14208.218;44593 B14208.198;44395 B14208.230;44467 B14208.201;44627 B14208.281;44671 B14208.280;44631 B14208.279;44675 B14208.277;44712 B14208.222;44758 B14208.206"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (49225) 8388608, degreeTerms% "12204 1;12207 -1;22627 -1;23407 -1;28959 -1;31130 -1;28979 -1;31137 -1;35864 -1;37999 -1;30815 -1;31234 -1;37954 -1;38091 -1;37968 -1;38100 -1;43693 -1;43714 -1;38617 -1;44023 -1;41492 -1;44282 -1;41504 -1;44287 -1;42896 -1;44593 -1;44395 -1;44467 -1;44627 -1;44671 -1;44631 -1;44675 -1;44712 -1;44758 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12204 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-684537) 67108864, degreeTerms% "12204 1;12206 -1;23181 -1;23447 -1;30810 -1;31229 -1;30815 -2;31234 -2;37954 -2;38091 -2;37968 -1;38100 -1;43693 -1;43714 -1;44049 -1;44083 -1;44392 -1;44464 -1;44395 -2;44467 -2;44627 -2;44671 -2;44631 -1;44675 -1;44712 -1;44758 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12206 B14208.174;23181 B14208.232;23447 B14208.183;30810 B14208.211;31229 B14208.184;30815 B14208.226;31234 B14208.185;37954 B14208.212;38091 B14208.186;30815 B14208.233;31234 B14208.187;37954 B14208.213;38091 B14208.188;37968 B14208.227;38100 B14208.189;43693 B14208.214;43714 B14208.190;44049 B14208.248;44083 B14208.199;44392 B14208.219;44464 B14208.200;44395 B14208.230;44467 B14208.201;44627 B14208.281;44671 B14208.280;44395 B14208.235;44467 B14208.203;44627 B14208.278;44671 B14208.276;44631 B14208.279;44675 B14208.277;44712 B14208.222;44758 B14208.206"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12204 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-746725) 67108864, degreeTerms% "12204 1;12205 -1;37862 -1;43793 -1;38611 -1;44021 -1;38617 -2;44023 -2;41492 -2;44282 -2;41504 -1;44287 -1;42896 -1;44593 -1;44049 -1;44083 -1;44392 -1;44464 -1;44395 -2;44467 -2;44627 -2;44671 -2;44631 -1;44675 -1;44712 -1;44758 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12205 B14208.174;37862 B14208.236;43793 B14208.191;38611 B14208.215;44021 B14208.192;38617 B14208.228;44023 B14208.193;41492 B14208.216;44282 B14208.194;38617 B14208.237;44023 B14208.195;41492 B14208.217;44282 B14208.196;41504 B14208.229;44287 B14208.197;42896 B14208.218;44593 B14208.198;44049 B14208.248;44083 B14208.199;44392 B14208.219;44464 B14208.200;44395 B14208.230;44467 B14208.201;44627 B14208.281;44671 B14208.280;44395 B14208.235;44467 B14208.203;44627 B14208.278;44671 B14208.276;44631 B14208.279;44675 B14208.277;44712 B14208.222;44758 B14208.206"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03666 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-601979) 33554432, degreeTerms% "03666 1;03667 -1;12216 -1;14120 -1;14162 -1;15275 -1;14312 -1;15310 -1;15348 -1;15718 -1;14366 -1;15524 -1;15586 -1;15824 -1;15674 -1;15844 -1;15862 -1;15897 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03667 B14208.142;12216 B14208.172;14120 B14208.163;14162 B14208.170;15275 B14208.164;14312 B14208.173;15310 B14208.247;15348 B14208.171;15718 B14208.274;14366 B14208.151;15524 B14208.152;15586 B14208.153;15824 B14208.154;15674 B14208.155;15844 B14208.246;15862 B14208.157;15897 B14208.158"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03666 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-48447) 8388608, degreeTerms% "03666 1;03681 -1;09371 -1;14120 -1;11619 -1;15275 -1;11644 -1;15310 -1;11913 -1;15718 -1;14059 -1;15524 -1;15266 -1;15824 -1;15296 -1;15844 -1;15710 -1;15897 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03681 B14208.142;09371 B14208.159;11619 B14208.160;11644 B14208.161;11913 B14208.275;14059 B14208.144;15266 B14208.146;15296 B14208.245;15710 B14208.150;14120 B14208.163;15275 B14208.164;15310 B14208.247;15718 B14208.274;15524 B14208.152;15824 B14208.154;15844 B14208.246;15897 B14208.158"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03666 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-117081) 67108864, degreeTerms% "03666 1;03676 -1;09390 -1;14162 -1;11619 -1;15275 -1;11675 -1;15348 -1;11913 -1;15718 -1;14131 -1;15586 -1;15266 -1;15824 -1;15339 -1;15862 -1;15710 -1;15897 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03676 B14208.142;09390 B14208.168;11619 B14208.160;11675 B14208.169;11913 B14208.275;14131 B14208.145;15266 B14208.146;15339 B14208.149;15710 B14208.150;14162 B14208.170;15275 B14208.164;15348 B14208.171;15718 B14208.274;15586 B14208.153;15824 B14208.154;15862 B14208.157;15897 B14208.158"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14384
end
end

/- ENReplay.Batches.Degree.B0225 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows14400

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03666 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1512761) 67108864, degreeTerms% "03666 1;03672 -1;09463 -1;14312 -1;11644 -1;15310 -1;11675 -1;15348 -1;11913 -1;15718 -1;14263 -1;15674 -1;15296 -1;15844 -1;15339 -1;15862 -1;15710 -1;15897 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03672 B14400.0;09463 B14400.1;11644 B14400.2;11675 B14400.3;11913 B14400.4;14263 B14400.5;15296 B14400.6;15339 B14400.7;15710 B14400.8;14312 B14400.9;15310 B14400.10;15348 B14400.11;15718 B14400.12;15674 B14400.13;15844 B14400.14;15862 B14400.15;15897 B14400.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03666 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-168483) 67108864, degreeTerms% "03666 1;03669 -1;12157 -1;14366 -1;14059 -1;15524 -1;14131 -1;15586 -1;15266 -1;15824 -1;14263 -1;15674 -1;15296 -1;15844 -1;15339 -1;15862 -1;15710 -1;15897 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03669 B14400.0;12157 B14400.17;14059 B14400.18;14131 B14400.19;15266 B14400.20;14263 B14400.5;15296 B14400.6;15339 B14400.7;15710 B14400.8;14366 B14400.21;15524 B14400.22;15586 B14400.23;15824 B14400.24;15674 B14400.13;15844 B14400.14;15862 B14400.15;15897 B14400.16"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12210 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-92507) 67108864, degreeTerms% "12210 1;12216 -1;21606 -1;23405 -1;23408 -1;31131 -1;23418 -1;31135 -1;31140 -1;38001 -1;23442 -1;31223 -1;31231 -1;38090 -1;31242 -1;38094 -1;38102 -1;43715 -1;43794 -1;44022 -1;44024 -1;44283 -1;44030 -1;44286 -1;44289 -1;44594 -1;44080 -1;44460 -1;44465 -1;44671 -1;44470 -1;44674 -1;44677 -1;44759 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12216 B14400.25;21606 B14400.26;23405 B14400.27;23408 B14400.28;31131 B14400.29;23418 B14400.30;31135 B14400.31;31140 B14400.32;38001 B14400.33;23442 B14400.34;31223 B14400.35;31231 B14400.36;38090 B14400.37;31242 B14400.38;38094 B14400.39;38102 B14400.40;43715 B14400.41;43794 B14400.42;44022 B14400.43;44024 B14400.44;44283 B14400.45;44030 B14400.46;44286 B14400.47;44289 B14400.48;44594 B14400.49;44080 B14400.50;44460 B14400.51;44465 B14400.52;44671 B14400.53;44470 B14400.54;44674 B14400.55;44677 B14400.56;44759 B14400.57"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12210 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (228225) 33554432, degreeTerms% "12210 1;12215 -1;22622 -1;23405 -1;28960 -1;31131 -1;28977 -1;31135 -1;35866 -1;38001 -1;30804 -1;31223 -1;37953 -1;38090 -1;37959 -1;38094 -1;43694 -1;43715 -1;38613 -1;44022 -1;41495 -1;44283 -1;41503 -1;44286 -1;42898 -1;44594 -1;44388 -1;44460 -1;44627 -1;44671 -1;44630 -1;44674 -1;44713 -1;44759 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12215 B14400.25;22622 B14400.58;23405 B14400.27;28960 B14400.59;31131 B14400.29;28977 B14400.60;31135 B14400.31;35866 B14400.61;38001 B14400.33;30804 B14400.62;31223 B14400.35;37953 B14400.63;38090 B14400.37;37959 B14400.64;38094 B14400.39;43694 B14400.65;43715 B14400.41;38613 B14400.66;44022 B14400.43;41495 B14400.67;44283 B14400.45;41503 B14400.68;44286 B14400.47;42898 B14400.69;44594 B14400.49;44388 B14400.70;44460 B14400.51;44627 B14400.71;44671 B14400.53;44630 B14400.72;44674 B14400.55;44713 B14400.73;44759 B14400.57"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12210 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (369509) 67108864, degreeTerms% "12210 1;12214 -1;22628 -1;23408 -1;28960 -1;31131 -1;28984 -1;31140 -1;35866 -1;38001 -1;30812 -1;31231 -1;37953 -1;38090 -1;37970 -1;38102 -1;43694 -1;43715 -1;38619 -1;44024 -1;41495 -1;44283 -1;41509 -1;44289 -1;42898 -1;44594 -1;44393 -1;44465 -1;44627 -1;44671 -1;44633 -1;44677 -1;44713 -1;44759 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12214 B14400.25;22628 B14400.74;23408 B14400.28;28960 B14400.59;31131 B14400.29;28984 B14400.75;31140 B14400.32;35866 B14400.61;38001 B14400.33;30812 B14400.76;31231 B14400.36;37953 B14400.63;38090 B14400.37;37970 B14400.77;38102 B14400.40;43694 B14400.65;43715 B14400.41;38619 B14400.78;44024 B14400.44;41495 B14400.67;44283 B14400.45;41509 B14400.79;44289 B14400.48;42898 B14400.69;44594 B14400.49;44393 B14400.80;44465 B14400.52;44627 B14400.71;44671 B14400.53;44633 B14400.81;44677 B14400.56;44713 B14400.73;44759 B14400.57"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12210 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-624193) 67108864, degreeTerms% "12210 1;12213 -1;22651 -1;23418 -1;28977 -1;31135 -1;28984 -1;31140 -1;35866 -1;38001 -1;30823 -1;31242 -1;37959 -1;38094 -1;37970 -1;38102 -1;43694 -1;43715 -1;38654 -1;44030 -1;41503 -1;44286 -1;41509 -1;44289 -1;42898 -1;44594 -1;44398 -1;44470 -1;44630 -1;44674 -1;44633 -1;44677 -1;44713 -1;44759 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12213 B14400.25;22651 B14400.82;23418 B14400.30;28977 B14400.60;31135 B14400.31;28984 B14400.75;31140 B14400.32;35866 B14400.61;38001 B14400.33;30823 B14400.83;31242 B14400.38;37959 B14400.64;38094 B14400.39;37970 B14400.77;38102 B14400.40;43694 B14400.65;43715 B14400.41;38654 B14400.84;44030 B14400.46;41503 B14400.68;44286 B14400.47;41509 B14400.79;44289 B14400.48;42898 B14400.69;44594 B14400.49;44398 B14400.85;44470 B14400.54;44630 B14400.72;44674 B14400.55;44633 B14400.81;44677 B14400.56;44713 B14400.73;44759 B14400.57"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12210 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (194259) 33554432, degreeTerms% "12210 1;12212 -1;23175 -1;23442 -1;30804 -1;31223 -1;30812 -1;31231 -1;37953 -1;38090 -1;30823 -1;31242 -1;37959 -1;38094 -1;37970 -1;38102 -1;43694 -1;43715 -1;44040 -1;44080 -1;44388 -1;44460 -1;44393 -1;44465 -1;44627 -1;44671 -1;44398 -1;44470 -1;44630 -1;44674 -1;44633 -1;44677 -1;44713 -1;44759 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12212 B14400.25;23175 B14400.86;23442 B14400.34;30804 B14400.62;31223 B14400.35;30812 B14400.76;31231 B14400.36;37953 B14400.63;38090 B14400.37;30823 B14400.83;31242 B14400.38;37959 B14400.64;38094 B14400.39;37970 B14400.77;38102 B14400.40;43694 B14400.65;43715 B14400.41;44040 B14400.87;44080 B14400.50;44388 B14400.70;44460 B14400.51;44393 B14400.80;44465 B14400.52;44627 B14400.71;44671 B14400.53;44398 B14400.85;44470 B14400.54;44630 B14400.72;44674 B14400.55;44633 B14400.81;44677 B14400.56;44713 B14400.73;44759 B14400.57"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12210 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-620163) 67108864, degreeTerms% "12210 1;12211 -1;37864 -1;43794 -1;38613 -1;44022 -1;38619 -1;44024 -1;41495 -1;44283 -1;38654 -1;44030 -1;41503 -1;44286 -1;41509 -1;44289 -1;42898 -1;44594 -1;44040 -1;44080 -1;44388 -1;44460 -1;44393 -1;44465 -1;44627 -1;44671 -1;44398 -1;44470 -1;44630 -1;44674 -1;44633 -1;44677 -1;44713 -1;44759 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12211 B14400.25;37864 B14400.88;43794 B14400.42;38613 B14400.66;44022 B14400.43;38619 B14400.78;44024 B14400.44;41495 B14400.67;44283 B14400.45;38654 B14400.84;44030 B14400.46;41503 B14400.68;44286 B14400.47;41509 B14400.79;44289 B14400.48;42898 B14400.69;44594 B14400.49;44040 B14400.87;44080 B14400.50;44388 B14400.70;44460 B14400.51;44393 B14400.80;44465 B14400.52;44627 B14400.71;44671 B14400.53;44398 B14400.85;44470 B14400.54;44630 B14400.72;44674 B14400.55;44633 B14400.81;44677 B14400.56;44713 B14400.73;44759 B14400.57"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03687 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-838929) 33554432, degreeTerms% "03687 1;03688 -1;12222 -1;14169 -2;15285 -1;14200 -1;15334 -2;15730 -1;14372 -1;15593 -2;15829 -1;15562 -1;15858 -2;15906 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03688 B14400.0;12222 B14400.89;14169 B14400.90;14169 B14400.91;15285 B14400.92;14200 B14400.9;15334 B14400.10;15334 B14400.11;15730 B14400.12;14372 B14400.93;15593 B14400.22;15593 B14400.23;15829 B14400.94;15562 B14400.13;15858 B14400.14;15858 B14400.15;15906 B14400.16"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03687 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (127543) 33554432, degreeTerms% "03687 1;03697 -1;09397 -1;14169 -1;11632 -1;15285 -1;11662 -1;15334 -1;11919 -1;15730 -1;14138 -1;15593 -1;15279 -1;15829 -1;15321 -1;15858 -1;15723 -1;15906 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03697 B14400.95;09397 B14400.96;11632 B14400.97;11662 B14400.2;11919 B14400.4;14138 B14400.18;15279 B14400.98;15321 B14400.6;15723 B14400.8;14169 B14400.90;15285 B14400.92;15334 B14400.10;15730 B14400.12;15593 B14400.22;15829 B14400.94;15858 B14400.14;15906 B14400.16"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (127543) 33554432, degreeTerms% "03687 1;03697 -1;09397 -1;14169 -1;11632 -1;15285 -1;11662 -1;15334 -1;11919 -1;15730 -1;14138 -1;15593 -1;15279 -1;15829 -1;15321 -1;15858 -1;15723 -1;15906 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03687 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-195467) 33554432, degreeTerms% "03687 1;03693 -1;09421 -1;14200 -1;11662 -2;15334 -2;11919 -1;15730 -1;14091 -1;15562 -1;15321 -2;15858 -2;15723 -1;15906 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03693 B14400.0;09421 B14400.1;11662 B14400.2;11662 B14400.3;11919 B14400.4;14091 B14400.5;15321 B14400.6;15321 B14400.7;15723 B14400.8;14200 B14400.9;15334 B14400.10;15334 B14400.11;15730 B14400.12;15562 B14400.13;15858 B14400.14;15858 B14400.15;15906 B14400.16"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03687 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-403853) 67108864, degreeTerms% "03687 1;03690 -1;12170 -1;14372 -1;14138 -2;15593 -2;15279 -1;15829 -1;14091 -1;15562 -1;15321 -2;15858 -2;15723 -1;15906 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03690 B14400.0;12170 B14400.99;14138 B14400.18;14138 B14400.19;15279 B14400.98;14091 B14400.5;15321 B14400.6;15321 B14400.7;15723 B14400.8;14372 B14400.93;15593 B14400.22;15593 B14400.23;15829 B14400.94;15562 B14400.13;15858 B14400.14;15858 B14400.15;15906 B14400.16"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12217 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (42235) 67108864, degreeTerms% "12217 1;12222 -1;21607 -1;23409 -2;31133 -1;23412 -1;31138 -2;38003 -1;23443 -1;31232 -2;38092 -1;31227 -1;38096 -2;43717 -1;43795 -1;44025 -2;44284 -1;44027 -1;44288 -2;44595 -1;44081 -1;44466 -2;44672 -1;44462 -1;44676 -2;44760 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12222 B14400.25;21607 B14400.26;23409 B14400.27;23409 B14400.28;31133 B14400.29;23412 B14400.30;31138 B14400.31;31138 B14400.32;38003 B14400.33;23443 B14400.100;31232 B14400.35;31232 B14400.36;38092 B14400.37;31227 B14400.38;38096 B14400.101;38096 B14400.102;43717 B14400.41;43795 B14400.42;44025 B14400.43;44025 B14400.44;44284 B14400.45;44027 B14400.46;44288 B14400.47;44288 B14400.48;44595 B14400.49;44081 B14400.103;44466 B14400.51;44466 B14400.52;44672 B14400.53;44462 B14400.54;44676 B14400.104;44676 B14400.105;44760 B14400.57"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12217 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (45351) 33554432, degreeTerms% "12217 1;12221 -1;22629 -1;23409 -1;28964 -1;31133 -1;28980 -1;31138 -1;35868 -1;38003 -1;30813 -1;31232 -1;37956 -1;38092 -1;37962 -1;38096 -1;43695 -1;43717 -1;38621 -1;44025 -1;41497 -1;44284 -1;41507 -1;44288 -1;42900 -1;44595 -1;44394 -1;44466 -1;44628 -1;44672 -1;44632 -1;44676 -1;44714 -1;44760 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12221 B14400.106;22629 B14400.58;23409 B14400.27;28964 B14400.59;31133 B14400.29;28980 B14400.60;31138 B14400.31;35868 B14400.61;38003 B14400.33;30813 B14400.62;31232 B14400.35;37956 B14400.63;38092 B14400.37;37962 B14400.107;38096 B14400.101;43695 B14400.65;43717 B14400.41;38621 B14400.66;44025 B14400.43;41497 B14400.67;44284 B14400.45;41507 B14400.68;44288 B14400.47;42900 B14400.69;44595 B14400.49;44394 B14400.70;44466 B14400.51;44628 B14400.71;44672 B14400.53;44632 B14400.108;44676 B14400.104;44714 B14400.73;44760 B14400.57"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (45351) 33554432, degreeTerms% "12217 1;12221 -1;22629 -1;23409 -1;28964 -1;31133 -1;28980 -1;31138 -1;35868 -1;38003 -1;30813 -1;31232 -1;37956 -1;38092 -1;37962 -1;38096 -1;43695 -1;43717 -1;38621 -1;44025 -1;41497 -1;44284 -1;41507 -1;44288 -1;42900 -1;44595 -1;44394 -1;44466 -1;44628 -1;44672 -1;44632 -1;44676 -1;44714 -1;44760 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows14400
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14416

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12217 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (856987) 67108864, degreeTerms% "12217 1;12220 -1;22634 -1;23412 -1;28980 -2;31138 -2;35868 -1;38003 -1;30808 -1;31227 -1;37962 -2;38096 -2;43695 -1;43717 -1;38634 -1;44027 -1;41507 -2;44288 -2;42900 -1;44595 -1;44390 -1;44462 -1;44632 -2;44676 -2;44714 -1;44760 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12220 B14400.25;22634 B14400.82;23412 B14400.30;28980 B14400.60;31138 B14400.31;28980 B14400.75;31138 B14400.32;35868 B14400.61;38003 B14400.33;30808 B14400.83;31227 B14400.38;37962 B14400.107;38096 B14400.101;37962 B14400.109;38096 B14400.102;43695 B14400.65;43717 B14400.41;38634 B14400.84;44027 B14400.46;41507 B14400.68;44288 B14400.47;41507 B14400.79;44288 B14400.48;42900 B14400.69;44595 B14400.49;44390 B14400.85;44462 B14400.54;44632 B14400.108;44676 B14400.104;44632 B14400.110;44676 B14400.105;44714 B14400.73;44760 B14400.57"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12217 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (70081) 8388608, degreeTerms% "12217 1;12219 -1;23176 -1;23443 -1;30813 -2;31232 -2;37956 -1;38092 -1;30808 -1;31227 -1;37962 -2;38096 -2;43695 -1;43717 -1;44041 -1;44081 -1;44394 -2;44466 -2;44628 -1;44672 -1;44390 -1;44462 -1;44632 -2;44676 -2;44714 -1;44760 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12219 B14400.25;23176 B14400.111;23443 B14400.100;30813 B14400.62;31232 B14400.35;30813 B14400.76;31232 B14400.36;37956 B14400.63;38092 B14400.37;30808 B14400.83;31227 B14400.38;37962 B14400.107;38096 B14400.101;37962 B14400.109;38096 B14400.102;43695 B14400.65;43717 B14400.41;44041 B14400.112;44081 B14400.103;44394 B14400.70;44466 B14400.51;44394 B14400.80;44466 B14400.52;44628 B14400.71;44672 B14400.53;44390 B14400.85;44462 B14400.54;44632 B14400.108;44676 B14400.104;44632 B14400.110;44676 B14400.105;44714 B14400.73;44760 B14400.57"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12217 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-589399) 33554432, degreeTerms% "12217 1;12218 -1;37866 -1;43795 -1;38621 -2;44025 -2;41497 -1;44284 -1;38634 -1;44027 -1;41507 -2;44288 -2;42900 -1;44595 -1;44041 -1;44081 -1;44394 -2;44466 -2;44628 -1;44672 -1;44390 -1;44462 -1;44632 -2;44676 -2;44714 -1;44760 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12218 B14400.25;37866 B14400.88;43795 B14400.42;38621 B14400.66;44025 B14400.43;38621 B14400.78;44025 B14400.44;41497 B14400.67;44284 B14400.45;38634 B14400.84;44027 B14400.46;41507 B14400.68;44288 B14400.47;41507 B14400.79;44288 B14400.48;42900 B14400.69;44595 B14400.49;44041 B14400.112;44081 B14400.103;44394 B14400.70;44466 B14400.51;44394 B14400.80;44466 B14400.52;44628 B14400.71;44672 B14400.53;44390 B14400.85;44462 B14400.54;44632 B14400.108;44676 B14400.104;44632 B14400.110;44676 B14400.105;44714 B14400.73;44760 B14400.57"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03703 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1902651) 67108864, degreeTerms% "03703 1;03704 -1;12228 -1;14175 -1;14319 -2;15363 -2;15415 -1;15781 -1;14331 -1;15512 -1;15636 -2;15834 -2;15876 -1;15912 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03704 B14400.0;12228 B14400.89;14175 B14400.90;14319 B14400.91;15363 B14400.113;14319 B14400.9;15363 B14400.114;15415 B14400.11;15781 B14400.12;14331 B14400.21;15512 B14400.22;15636 B14400.23;15834 B14400.24;15636 B14400.13;15834 B14400.115;15876 B14400.15;15912 B14400.16"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03703 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-863405) 67108864, degreeTerms% "03703 1;03714 -1;09404 -1;14175 -1;11682 -2;15363 -2;11924 -1;15781 -1;14053 -1;15512 -1;15290 -2;15834 -2;15739 -1;15912 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03714 B14400.0;09404 B14400.96;11682 B14400.97;11682 B14400.2;11924 B14400.4;14053 B14400.18;15290 B14400.20;15290 B14400.116;15739 B14400.8;14175 B14400.90;15363 B14400.113;15363 B14400.114;15781 B14400.12;15512 B14400.22;15834 B14400.24;15834 B14400.115;15912 B14400.16"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03703 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-119443) 8388608, degreeTerms% "03703 1;03709 -1;09470 -1;14319 -1;11682 -1;15363 -1;11752 -1;15415 -1;11924 -1;15781 -1;14243 -1;15636 -1;15290 -1;15834 -1;15403 -1;15876 -1;15739 -1;15912 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03709 B14400.117;09470 B14400.118;11682 B14400.97;11752 B14400.3;11924 B14400.4;14243 B14400.19;15290 B14400.20;15403 B14400.7;15739 B14400.8;14319 B14400.91;15363 B14400.113;15415 B14400.11;15781 B14400.12;15636 B14400.23;15834 B14400.24;15876 B14400.15;15912 B14400.16"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-119443) 8388608, degreeTerms% "03703 1;03709 -1;09470 -1;14319 -1;11682 -1;15363 -1;11752 -1;15415 -1;11924 -1;15781 -1;14243 -1;15636 -1;15290 -1;15834 -1;15403 -1;15876 -1;15739 -1;15912 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03703 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1923701) 67108864, degreeTerms% "03703 1;03706 -1;12139 -1;14331 -1;14053 -1;15512 -1;14243 -2;15636 -2;15290 -2;15834 -2;15403 -1;15876 -1;15739 -1;15912 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03706 B14400.0;12139 B14400.17;14053 B14400.18;14243 B14400.19;15290 B14400.20;14243 B14400.5;15290 B14400.116;15403 B14400.7;15739 B14400.8;14331 B14400.21;15512 B14400.22;15636 B14400.23;15834 B14400.24;15636 B14400.13;15834 B14400.115;15876 B14400.15;15912 B14400.16"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12223 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3683837) 67108864, degreeTerms% "12223 1;12228 -1;21608 -1;23410 -1;23419 -2;31141 -2;31149 -1;38008 -1;23439 -1;31222 -1;31239 -2;38093 -2;38104 -1;43718 -1;43796 -1;44026 -1;44031 -2;44290 -2;44293 -1;44596 -1;44078 -1;44459 -1;44468 -2;44673 -2;44678 -1;44761 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12228 B14400.25;21608 B14400.26;23410 B14400.27;23419 B14400.28;31141 B14400.29;23419 B14400.30;31141 B14400.31;31149 B14400.32;38008 B14400.33;23439 B14400.34;31222 B14400.35;31239 B14400.36;38093 B14400.37;31239 B14400.38;38093 B14400.39;38104 B14400.40;43718 B14400.41;43796 B14400.42;44026 B14400.43;44031 B14400.44;44290 B14400.45;44031 B14400.46;44290 B14400.47;44293 B14400.48;44596 B14400.49;44078 B14400.50;44459 B14400.51;44468 B14400.52;44673 B14400.53;44468 B14400.54;44673 B14400.55;44678 B14400.119;44761 B14400.57"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12223 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-154597) 16777216, degreeTerms% "12223 1;12227 -1;22630 -1;23410 -1;28985 -2;31141 -2;35875 -1;38008 -1;30803 -1;31222 -1;37958 -2;38093 -2;43697 -1;43718 -1;38630 -1;44026 -1;41530 -2;44290 -2;42910 -1;44596 -1;44387 -1;44459 -1;44629 -2;44673 -2;44715 -1;44761 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12227 B14400.25;22630 B14400.58;23410 B14400.27;28985 B14400.59;31141 B14400.29;28985 B14400.60;31141 B14400.31;35875 B14400.61;38008 B14400.33;30803 B14400.62;31222 B14400.35;37958 B14400.63;38093 B14400.37;37958 B14400.64;38093 B14400.39;43697 B14400.65;43718 B14400.41;38630 B14400.66;44026 B14400.43;41530 B14400.67;44290 B14400.45;41530 B14400.68;44290 B14400.47;42910 B14400.69;44596 B14400.49;44387 B14400.70;44459 B14400.51;44629 B14400.71;44673 B14400.53;44629 B14400.72;44673 B14400.55;44715 B14400.73;44761 B14400.57"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12223 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-151625) 16777216, degreeTerms% "12223 1;12226 -1;22652 -1;23419 -1;28985 -1;31141 -1;29002 -1;31149 -1;35875 -1;38008 -1;30820 -1;31239 -1;37958 -1;38093 -1;37976 -1;38104 -1;43697 -1;43718 -1;38659 -1;44031 -1;41530 -1;44290 -1;41540 -1;44293 -1;42910 -1;44596 -1;44396 -1;44468 -1;44629 -1;44673 -1;44634 -1;44678 -1;44715 -1;44761 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12226 B14400.120;22652 B14400.74;23419 B14400.28;28985 B14400.59;31141 B14400.29;29002 B14400.75;31149 B14400.32;35875 B14400.61;38008 B14400.33;30820 B14400.76;31239 B14400.36;37958 B14400.63;38093 B14400.37;37976 B14400.77;38104 B14400.40;43697 B14400.65;43718 B14400.41;38659 B14400.78;44031 B14400.44;41530 B14400.67;44290 B14400.45;41540 B14400.79;44293 B14400.48;42910 B14400.69;44596 B14400.49;44396 B14400.80;44468 B14400.52;44629 B14400.71;44673 B14400.53;44634 B14400.121;44678 B14400.119;44715 B14400.73;44761 B14400.57"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-151625) 16777216, degreeTerms% "12223 1;12226 -1;22652 -1;23419 -1;28985 -1;31141 -1;29002 -1;31149 -1;35875 -1;38008 -1;30820 -1;31239 -1;37958 -1;38093 -1;37976 -1;38104 -1;43697 -1;43718 -1;38659 -1;44031 -1;41530 -1;44290 -1;41540 -1;44293 -1;42910 -1;44596 -1;44396 -1;44468 -1;44629 -1;44673 -1;44634 -1;44678 -1;44715 -1;44761 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12223 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2644193) 67108864, degreeTerms% "12223 1;12225 -1;23169 -1;23439 -1;30803 -1;31222 -1;30820 -2;31239 -2;37958 -2;38093 -2;37976 -1;38104 -1;43697 -1;43718 -1;44033 -1;44078 -1;44387 -1;44459 -1;44396 -2;44468 -2;44629 -2;44673 -2;44634 -1;44678 -1;44715 -1;44761 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12225 B14400.25;23169 B14400.86;23439 B14400.34;30803 B14400.62;31222 B14400.35;30820 B14400.76;31239 B14400.36;37958 B14400.63;38093 B14400.37;30820 B14400.83;31239 B14400.38;37958 B14400.64;38093 B14400.39;37976 B14400.77;38104 B14400.40;43697 B14400.65;43718 B14400.41;44033 B14400.87;44078 B14400.50;44387 B14400.70;44459 B14400.51;44396 B14400.80;44468 B14400.52;44629 B14400.71;44673 B14400.53;44396 B14400.85;44468 B14400.54;44629 B14400.72;44673 B14400.55;44634 B14400.121;44678 B14400.119;44715 B14400.73;44761 B14400.57"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12223 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-278515) 16777216, degreeTerms% "12223 1;12224 -1;37871 -1;43796 -1;38630 -1;44026 -1;38659 -2;44031 -2;41530 -2;44290 -2;41540 -1;44293 -1;42910 -1;44596 -1;44033 -1;44078 -1;44387 -1;44459 -1;44396 -2;44468 -2;44629 -2;44673 -2;44634 -1;44678 -1;44715 -1;44761 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12224 B14400.25;37871 B14400.88;43796 B14400.42;38630 B14400.66;44026 B14400.43;38659 B14400.78;44031 B14400.44;41530 B14400.67;44290 B14400.45;38659 B14400.84;44031 B14400.46;41530 B14400.68;44290 B14400.47;41540 B14400.79;44293 B14400.48;42910 B14400.69;44596 B14400.49;44033 B14400.87;44078 B14400.50;44387 B14400.70;44459 B14400.51;44396 B14400.80;44468 B14400.52;44629 B14400.71;44673 B14400.53;44396 B14400.85;44468 B14400.54;44629 B14400.72;44673 B14400.55;44634 B14400.121;44678 B14400.119;44715 B14400.73;44761 B14400.57"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03731 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1355527) 67108864, degreeTerms% "03731 1;03732 -1;12234 -1;14207 -2;15375 -1;14325 -1;15399 -2;15786 -1;14337 -1;15537 -2;15850 -1;15642 -1;15864 -2;15921 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03732 B14400.0;12234 B14400.89;14207 B14400.90;14207 B14400.91;15375 B14400.113;14325 B14400.9;15399 B14400.114;15399 B14400.122;15786 B14400.12;14337 B14400.21;15537 B14400.22;15537 B14400.23;15850 B14400.24;15642 B14400.13;15864 B14400.115;15864 B14400.123;15921 B14400.16"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03731 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-55241) 16777216, degreeTerms% "03731 1;03741 -1;09427 -1;14207 -1;11702 -1;15375 -1;11720 -1;15399 -1;11934 -1;15786 -1;14078 -1;15537 -1;15316 -1;15850 -1;15340 -1;15864 -1;15756 -1;15921 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03741 B14400.95;09427 B14400.96;11702 B14400.97;11720 B14400.2;11934 B14400.4;14078 B14400.18;15316 B14400.20;15340 B14400.116;15756 B14400.8;14207 B14400.90;15375 B14400.113;15399 B14400.114;15786 B14400.12;15537 B14400.22;15850 B14400.24;15864 B14400.115;15921 B14400.16"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14416
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14432

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03731 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-55241) 16777216, degreeTerms% "03731 1;03741 -1;09427 -1;14207 -1;11702 -1;15375 -1;11720 -1;15399 -1;11934 -1;15786 -1;14078 -1;15537 -1;15316 -1;15850 -1;15340 -1;15864 -1;15756 -1;15921 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03741 B14400.95;09427 B14400.96;11702 B14400.97;11720 B14400.2;11934 B14400.4;14078 B14400.18;15316 B14400.20;15340 B14400.116;15756 B14400.8;14207 B14400.90;15375 B14400.113;15399 B14400.114;15786 B14400.12;15537 B14400.22;15850 B14400.24;15864 B14400.115;15921 B14400.16"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03731 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-56923) 2097152, degreeTerms% "03731 1;03737 -1;09483 -1;14325 -1;11720 -2;15399 -2;11934 -1;15786 -1;14250 -1;15642 -1;15340 -2;15864 -2;15756 -1;15921 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03737 B14400.0;09483 B14400.1;11720 B14400.2;11720 B14400.3;11934 B14400.4;14250 B14400.5;15340 B14400.116;15340 B14400.124;15756 B14400.8;14325 B14400.9;15399 B14400.114;15399 B14400.122;15786 B14400.12;15642 B14400.13;15864 B14400.115;15864 B14400.123;15921 B14400.16"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨511, (0, 3), (1, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03731 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-210637) 16777216, degreeTerms% "03731 1;03734 -1;12145 -1;14337 -1;14078 -2;15537 -2;15316 -1;15850 -1;14250 -1;15642 -1;15340 -2;15864 -2;15756 -1;15921 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03734 B14400.0;12145 B14400.17;14078 B14400.18;14078 B14400.19;15316 B14400.20;14250 B14400.5;15340 B14400.116;15340 B14400.124;15756 B14400.8;14337 B14400.21;15537 B14400.22;15537 B14400.23;15850 B14400.24;15642 B14400.13;15864 B14400.115;15864 B14400.123;15921 B14400.16"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00511.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12229 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-152279) 16777216, degreeTerms% "12229 1;12234 -1;21609 -1;23413 -2;31143 -1;23420 -1;31145 -2;38009 -1;23440 -1;31225 -2;38095 -1;31240 -1;38097 -2;43719 -1;43797 -1;44028 -2;44291 -1;44032 -1;44292 -2;44597 -1;44079 -1;44461 -2;44675 -1;44469 -1;44677 -2;44762 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12234 B14400.25;21609 B14400.26;23413 B14400.27;23413 B14400.28;31143 B14400.29;23420 B14400.30;31145 B14400.31;31145 B14400.32;38009 B14400.33;23440 B14400.34;31225 B14400.35;31225 B14400.36;38095 B14400.37;31240 B14400.38;38097 B14400.39;38097 B14400.40;43719 B14400.41;43797 B14400.42;44028 B14400.43;44028 B14400.44;44291 B14400.45;44032 B14400.46;44292 B14400.47;44292 B14400.48;44597 B14400.49;44079 B14400.50;44461 B14400.51;44461 B14400.52;44675 B14400.53;44469 B14400.54;44677 B14400.55;44677 B14400.119;44762 B14400.57"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12229 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (2625) 8388608, degreeTerms% "12229 1;12233 -1;22635 -1;23413 -1;28987 -1;31143 -1;28991 -1;31145 -1;35877 -1;38009 -1;30806 -1;31225 -1;37961 -1;38095 -1;37964 -1;38097 -1;43699 -1;43719 -1;38636 -1;44028 -1;41531 -1;44291 -1;41533 -1;44292 -1;42911 -1;44597 -1;44389 -1;44461 -1;44631 -1;44675 -1;44633 -1;44677 -1;44716 -1;44762 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12233 B14400.106;22635 B14400.58;23413 B14400.27;28987 B14400.59;31143 B14400.29;28991 B14400.60;31145 B14400.31;35877 B14400.61;38009 B14400.33;30806 B14400.62;31225 B14400.35;37961 B14400.63;38095 B14400.37;37964 B14400.64;38097 B14400.39;43699 B14400.65;43719 B14400.41;38636 B14400.66;44028 B14400.43;41531 B14400.67;44291 B14400.45;41533 B14400.68;44292 B14400.47;42911 B14400.69;44597 B14400.49;44389 B14400.70;44461 B14400.51;44631 B14400.71;44675 B14400.53;44633 B14400.72;44677 B14400.55;44716 B14400.73;44762 B14400.57"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (2625) 8388608, degreeTerms% "12229 1;12233 -1;22635 -1;23413 -1;28987 -1;31143 -1;28991 -1;31145 -1;35877 -1;38009 -1;30806 -1;31225 -1;37961 -1;38095 -1;37964 -1;38097 -1;43699 -1;43719 -1;38636 -1;44028 -1;41531 -1;44291 -1;41533 -1;44292 -1;42911 -1;44597 -1;44389 -1;44461 -1;44631 -1;44675 -1;44633 -1;44677 -1;44716 -1;44762 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12229 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1018833) 67108864, degreeTerms% "12229 1;12232 -1;22653 -1;23420 -1;28991 -2;31145 -2;35877 -1;38009 -1;30821 -1;31240 -1;37964 -2;38097 -2;43699 -1;43719 -1;38660 -1;44032 -1;41533 -2;44292 -2;42911 -1;44597 -1;44397 -1;44469 -1;44633 -2;44677 -2;44716 -1;44762 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12232 B14400.25;22653 B14400.82;23420 B14400.30;28991 B14400.60;31145 B14400.31;28991 B14400.75;31145 B14400.32;35877 B14400.61;38009 B14400.33;30821 B14400.83;31240 B14400.38;37964 B14400.64;38097 B14400.39;37964 B14400.77;38097 B14400.40;43699 B14400.65;43719 B14400.41;38660 B14400.84;44032 B14400.46;41533 B14400.68;44292 B14400.47;41533 B14400.79;44292 B14400.48;42911 B14400.69;44597 B14400.49;44397 B14400.85;44469 B14400.54;44633 B14400.72;44677 B14400.55;44633 B14400.121;44677 B14400.119;44716 B14400.73;44762 B14400.57"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12229 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (6461) 16777216, degreeTerms% "12229 1;12231 -1;23170 -1;23440 -1;30806 -2;31225 -2;37961 -1;38095 -1;30821 -1;31240 -1;37964 -2;38097 -2;43699 -1;43719 -1;44034 -1;44079 -1;44389 -2;44461 -2;44631 -1;44675 -1;44397 -1;44469 -1;44633 -2;44677 -2;44716 -1;44762 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12231 B14400.25;23170 B14400.86;23440 B14400.34;30806 B14400.62;31225 B14400.35;30806 B14400.76;31225 B14400.36;37961 B14400.63;38095 B14400.37;30821 B14400.83;31240 B14400.38;37964 B14400.64;38097 B14400.39;37964 B14400.77;38097 B14400.40;43699 B14400.65;43719 B14400.41;44034 B14400.87;44079 B14400.50;44389 B14400.70;44461 B14400.51;44389 B14400.80;44461 B14400.52;44631 B14400.71;44675 B14400.53;44397 B14400.85;44469 B14400.54;44633 B14400.72;44677 B14400.55;44633 B14400.121;44677 B14400.119;44716 B14400.73;44762 B14400.57"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5879, (1, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12229 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-671091) 16777216, degreeTerms% "12229 1;12230 -1;37872 -1;43797 -1;38636 -2;44028 -2;41531 -1;44291 -1;38660 -1;44032 -1;41533 -2;44292 -2;42911 -1;44597 -1;44034 -1;44079 -1;44389 -2;44461 -2;44631 -1;44675 -1;44397 -1;44469 -1;44633 -2;44677 -2;44716 -1;44762 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12230 B14400.25;37872 B14400.88;43797 B14400.42;38636 B14400.66;44028 B14400.43;38636 B14400.78;44028 B14400.44;41531 B14400.67;44291 B14400.45;38660 B14400.84;44032 B14400.46;41533 B14400.68;44292 B14400.47;41533 B14400.79;44292 B14400.48;42911 B14400.69;44597 B14400.49;44034 B14400.87;44079 B14400.50;44389 B14400.70;44461 B14400.51;44389 B14400.80;44461 B14400.52;44631 B14400.71;44675 B14400.53;44397 B14400.85;44469 B14400.54;44633 B14400.72;44677 B14400.55;44633 B14400.121;44677 B14400.119;44716 B14400.73;44762 B14400.57"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05879.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03763 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-392745) 8388608, degreeTerms% "03763 1;03765 -1;12239 -1;14402 -1;14424 -3;15703 -3;15743 -3;15890 -3;15915 -1;15931 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03765 B14400.125;12239 B14400.126;14402 B14400.127;14424 B14400.128;15703 B14400.129;14424 B14400.130;15703 B14400.131;15743 B14400.132;15890 B14400.133;14424 B14400.134;15703 B14400.135;15743 B14400.136;15890 B14400.137;15743 B14400.138;15890 B14400.139;15915 B14400.140;15931 B14400.141"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03763 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-968675) 67108864, degreeTerms% "03763 1;03766 -1;12238 -1;14402 -1;14422 -3;15703 -3;15741 -3;15890 -3;15913 -1;15931 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03766 B14400.125;12238 B14400.142;14402 B14400.127;14422 B14400.143;15703 B14400.129;14422 B14400.144;15703 B14400.131;15741 B14400.145;15890 B14400.133;14422 B14400.146;15703 B14400.135;15741 B14400.147;15890 B14400.137;15741 B14400.148;15890 B14400.139;15913 B14400.149;15931 B14400.141"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03763 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-921693) 67108864, degreeTerms% "03763 1;03764 -1;12274 -1;14424 -1;14422 -1;15703 -1;14484 -2;15743 -2;15741 -2;15890 -2;15796 -1;15915 -1;15913 -1;15931 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03764 B14400.150;12274 B14400.151;14422 B14400.143;14424 B14400.128;15703 B14400.129;14484 B14400.152;15741 B14400.145;15743 B14400.132;15890 B14400.133;14484 B14400.153;15741 B14400.147;15743 B14400.136;15890 B14400.137;15796 B14400.154;15913 B14400.149;15915 B14400.140;15931 B14400.141"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-921693) 67108864, degreeTerms% "03763 1;03764 -1;12274 -1;14424 -1;14422 -1;15703 -1;14484 -2;15743 -2;15741 -2;15890 -2;15796 -1;15915 -1;15913 -1;15931 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def row13 : WeightedRow := ⟨mkRat (-921693) 67108864, degreeTerms% "03763 1;03764 -1;12274 -1;14424 -1;14422 -1;15703 -1;14484 -2;15743 -2;15741 -2;15890 -2;15796 -1;15915 -1;15913 -1;15931 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12235 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1559217) 33554432, degreeTerms% "12235 1;12239 -1;21610 -1;23448 -1;23455 -3;31246 -3;31257 -3;38106 -3;38114 -1;43720 -1;43803 -1;44114 -1;44121 -3;44527 -3;44538 -3;44725 -3;44736 -1;44781 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12239 B14400.142;21610 B14400.155;23448 B14400.156;23455 B14400.157;31246 B14400.158;23455 B14400.159;31246 B14400.160;31257 B14400.161;38106 B14400.162;23455 B14400.163;31246 B14400.164;31257 B14400.165;38106 B14400.166;31257 B14400.167;38106 B14400.168;38114 B14400.169;43720 B14400.170;43803 B14400.171;44114 B14400.172;44121 B14400.173;44527 B14400.174;44121 B14400.175;44527 B14400.176;44538 B14400.177;44725 B14400.178;44121 B14400.179;44527 B14400.180;44538 B14400.181;44725 B14400.182;44538 B14400.183;44725 B14400.184;44736 B14400.185;44781 B14400.186"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12235 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (939549) 67108864, degreeTerms% "12235 1;12238 -1;23182 -1;23448 -1;30827 -3;31246 -3;37979 -3;38106 -3;43703 -1;43720 -1;44084 -1;44114 -1;44472 -3;44527 -3;44679 -3;44725 -3;44763 -1;44781 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12238 B14400.142;23182 B14400.187;23448 B14400.156;30827 B14400.188;31246 B14400.158;30827 B14400.189;31246 B14400.160;37979 B14400.190;38106 B14400.162;30827 B14400.191;31246 B14400.164;37979 B14400.192;38106 B14400.166;37979 B14400.193;38106 B14400.168;43703 B14400.194;43720 B14400.170;44084 B14400.195;44114 B14400.172;44472 B14400.196;44527 B14400.174;44472 B14400.197;44527 B14400.176;44679 B14400.198;44725 B14400.178;44472 B14400.199;44527 B14400.180;44679 B14400.200;44725 B14400.182;44679 B14400.201;44725 B14400.184;44763 B14400.202;44781 B14400.186"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14432
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14448

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12235 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-55893) 67108864, degreeTerms% "12235 1;12237 -1;23186 -1;23455 -1;30827 -1;31246 -1;30837 -2;31257 -2;37979 -2;38106 -2;37989 -1;38114 -1;43703 -1;43720 -1;44089 -1;44121 -1;44472 -1;44527 -1;44483 -2;44538 -2;44679 -2;44725 -2;44690 -1;44736 -1;44763 -1;44781 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12237 B14400.203;23186 B14400.204;23455 B14400.157;30827 B14400.188;31246 B14400.158;30837 B14400.205;31257 B14400.161;37979 B14400.190;38106 B14400.162;30837 B14400.206;31257 B14400.165;37979 B14400.192;38106 B14400.166;37989 B14400.207;38114 B14400.169;43703 B14400.194;43720 B14400.170;44089 B14400.208;44121 B14400.173;44472 B14400.196;44527 B14400.174;44483 B14400.209;44538 B14400.177;44679 B14400.198;44725 B14400.178;44483 B14400.210;44538 B14400.181;44679 B14400.200;44725 B14400.182;44690 B14400.211;44736 B14400.185;44763 B14400.202;44781 B14400.186"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-55893) 67108864, degreeTerms% "12235 1;12237 -1;23186 -1;23455 -1;30827 -1;31246 -1;30837 -2;31257 -2;37979 -2;38106 -2;37989 -1;38114 -1;43703 -1;43720 -1;44089 -1;44121 -1;44472 -1;44527 -1;44483 -2;44538 -2;44679 -2;44725 -2;44690 -1;44736 -1;44763 -1;44781 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def row2 : WeightedRow := ⟨mkRat (-55893) 67108864, degreeTerms% "12235 1;12237 -1;23186 -1;23455 -1;30827 -1;31246 -1;30837 -2;31257 -2;37979 -2;38106 -2;37989 -1;38114 -1;43703 -1;43720 -1;44089 -1;44121 -1;44472 -1;44527 -1;44483 -2;44538 -2;44679 -2;44725 -2;44690 -1;44736 -1;44763 -1;44781 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12235 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2284125) 67108864, degreeTerms% "12235 1;12236 -1;43651 -1;43803 -1;44084 -1;44114 -1;44089 -3;44121 -3;44472 -3;44527 -3;44483 -3;44538 -3;44679 -3;44725 -3;44690 -1;44736 -1;44763 -1;44781 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12236 B14400.142;43651 B14400.212;43803 B14400.171;44084 B14400.195;44114 B14400.172;44089 B14400.208;44121 B14400.173;44472 B14400.196;44527 B14400.174;44089 B14400.213;44121 B14400.175;44472 B14400.197;44527 B14400.176;44483 B14400.209;44538 B14400.177;44679 B14400.198;44725 B14400.178;44089 B14400.214;44121 B14400.179;44472 B14400.199;44527 B14400.180;44483 B14400.210;44538 B14400.181;44679 B14400.200;44725 B14400.182;44483 B14400.215;44538 B14400.183;44679 B14400.201;44725 B14400.184;44690 B14400.211;44736 B14400.185;44763 B14400.202;44781 B14400.186"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03775 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1423191) 67108864, degreeTerms% "03775 1;03778 -1;12244 -1;14408 -2;15708 -1;14430 -2;15715 -4;15895 -2;15748 -1;15901 -2;15935 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03778 B14400.125;12244 B14400.142;14408 B14400.127;14408 B14400.143;15708 B14400.129;14430 B14400.144;15715 B14400.131;15715 B14400.145;15895 B14400.133;14430 B14400.146;15715 B14400.135;15715 B14400.147;15895 B14400.137;15748 B14400.148;15901 B14400.139;15901 B14400.149;15935 B14400.141"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03775 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-363039) 33554432, degreeTerms% "03775 1;03777 -1;12254 -1;14408 -1;14440 -1;15708 -1;14457 -2;15715 -2;15758 -2;15895 -2;15776 -1;15901 -1;15922 -1;15935 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03777 B14400.216;12254 B14400.126;14408 B14400.127;14440 B14400.128;15708 B14400.129;14457 B14400.130;15715 B14400.131;15758 B14400.132;15895 B14400.133;14457 B14400.134;15715 B14400.135;15758 B14400.136;15895 B14400.137;15776 B14400.138;15901 B14400.139;15922 B14400.140;15935 B14400.141"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-363039) 33554432, degreeTerms% "03775 1;03777 -1;12254 -1;14408 -1;14440 -1;15708 -1;14457 -2;15715 -2;15758 -2;15895 -2;15776 -1;15901 -1;15922 -1;15935 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03775 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-760669) 33554432, degreeTerms% "03775 1;03776 -1;12280 -1;14430 -1;14457 -2;15715 -2;15758 -1;15895 -1;14489 -1;15748 -1;15776 -2;15901 -2;15922 -1;15935 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03776 B14400.217;12280 B14400.218;14430 B14400.144;14457 B14400.130;15715 B14400.131;14457 B14400.152;15715 B14400.145;15758 B14400.132;15895 B14400.133;14489 B14400.219;15748 B14400.148;15776 B14400.138;15901 B14400.139;15776 B14400.154;15901 B14400.149;15922 B14400.140;15935 B14400.141"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-760669) 33554432, degreeTerms% "03775 1;03776 -1;12280 -1;14430 -1;14457 -2;15715 -2;15758 -1;15895 -1;14489 -1;15748 -1;15776 -2;15901 -2;15922 -1;15935 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12240 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (300801) 67108864, degreeTerms% "12240 1;12244 -1;21611 -1;23449 -2;31247 -1;23456 -2;31248 -4;38107 -2;31258 -1;38108 -2;43721 -1;43804 -1;44115 -2;44528 -1;44122 -2;44529 -4;44726 -2;44539 -1;44727 -2;44782 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12244 B14400.142;21611 B14400.155;23449 B14400.156;23449 B14400.157;31247 B14400.158;23456 B14400.159;31248 B14400.160;31248 B14400.161;38107 B14400.162;23456 B14400.163;31248 B14400.164;31248 B14400.165;38107 B14400.166;31258 B14400.167;38108 B14400.168;38108 B14400.169;43721 B14400.170;43804 B14400.171;44115 B14400.172;44115 B14400.173;44528 B14400.174;44122 B14400.175;44529 B14400.176;44529 B14400.177;44726 B14400.178;44122 B14400.179;44529 B14400.180;44529 B14400.181;44726 B14400.182;44539 B14400.183;44727 B14400.184;44727 B14400.185;44782 B14400.186"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12240 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (245147) 33554432, degreeTerms% "12240 1;12243 -1;23183 -1;23449 -1;30828 -1;31247 -1;30829 -2;31248 -2;37980 -2;38107 -2;37981 -1;38108 -1;43704 -1;43721 -1;44085 -1;44115 -1;44473 -1;44528 -1;44474 -2;44529 -2;44680 -2;44726 -2;44681 -1;44727 -1;44764 -1;44782 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12243 B14400.220;23183 B14400.187;23449 B14400.156;30828 B14400.188;31247 B14400.158;30829 B14400.189;31248 B14400.160;37980 B14400.190;38107 B14400.162;30829 B14400.191;31248 B14400.164;37980 B14400.192;38107 B14400.166;37981 B14400.193;38108 B14400.168;43704 B14400.194;43721 B14400.170;44085 B14400.221;44115 B14400.172;44473 B14400.196;44528 B14400.174;44474 B14400.197;44529 B14400.176;44680 B14400.198;44726 B14400.178;44474 B14400.199;44529 B14400.180;44680 B14400.200;44726 B14400.182;44681 B14400.201;44727 B14400.184;44764 B14400.202;44782 B14400.186"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (245147) 33554432, degreeTerms% "12240 1;12243 -1;23183 -1;23449 -1;30828 -1;31247 -1;30829 -2;31248 -2;37980 -2;38107 -2;37981 -1;38108 -1;43704 -1;43721 -1;44085 -1;44115 -1;44473 -1;44528 -1;44474 -2;44529 -2;44680 -2;44726 -2;44681 -1;44727 -1;44764 -1;44782 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12240 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (160747) 16777216, degreeTerms% "12240 1;12242 -1;23187 -1;23456 -1;30829 -2;31248 -2;37980 -1;38107 -1;30838 -1;31258 -1;37981 -2;38108 -2;43704 -1;43721 -1;44090 -1;44122 -1;44474 -2;44529 -2;44680 -1;44726 -1;44484 -1;44539 -1;44681 -2;44727 -2;44764 -1;44782 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12242 B14400.222;23187 B14400.223;23456 B14400.159;30829 B14400.189;31248 B14400.160;30829 B14400.205;31248 B14400.161;37980 B14400.190;38107 B14400.162;30838 B14400.224;31258 B14400.167;37981 B14400.193;38108 B14400.168;37981 B14400.207;38108 B14400.169;43704 B14400.194;43721 B14400.170;44090 B14400.213;44122 B14400.175;44474 B14400.197;44529 B14400.176;44474 B14400.209;44529 B14400.177;44680 B14400.198;44726 B14400.178;44484 B14400.215;44539 B14400.183;44681 B14400.201;44727 B14400.184;44681 B14400.211;44727 B14400.185;44764 B14400.202;44782 B14400.186"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (160747) 16777216, degreeTerms% "12240 1;12242 -1;23187 -1;23456 -1;30829 -2;31248 -2;37980 -1;38107 -1;30838 -1;31258 -1;37981 -2;38108 -2;43704 -1;43721 -1;44090 -1;44122 -1;44474 -2;44529 -2;44680 -1;44726 -1;44484 -1;44539 -1;44681 -2;44727 -2;44764 -1;44782 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12240 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-655821) 16777216, degreeTerms% "12240 1;12241 -1;43652 -1;43804 -1;44085 -2;44115 -2;44473 -1;44528 -1;44090 -2;44122 -2;44474 -4;44529 -4;44680 -2;44726 -2;44484 -1;44539 -1;44681 -2;44727 -2;44764 -1;44782 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12241 B14400.142;43652 B14400.212;43804 B14400.171;44085 B14400.221;44115 B14400.172;44085 B14400.208;44115 B14400.173;44473 B14400.196;44528 B14400.174;44090 B14400.213;44122 B14400.175;44474 B14400.197;44529 B14400.176;44474 B14400.209;44529 B14400.177;44680 B14400.198;44726 B14400.178;44090 B14400.214;44122 B14400.179;44474 B14400.199;44529 B14400.180;44474 B14400.210;44529 B14400.181;44680 B14400.200;44726 B14400.182;44484 B14400.215;44539 B14400.183;44681 B14400.201;44727 B14400.184;44681 B14400.211;44727 B14400.185;44764 B14400.202;44782 B14400.186"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12245 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-94273) 16777216, degreeTerms% "12245 1;12249 -1;21612 -1;23451 -1;23458 -3;31250 -3;31260 -3;38109 -3;38116 -1;43722 -1;43799 -1;44116 -1;44123 -3;44530 -3;44540 -3;44728 -3;44737 -1;44783 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12249 B14400.142;21612 B14400.155;23451 B14400.156;23458 B14400.157;31250 B14400.158;23458 B14400.159;31250 B14400.160;31260 B14400.161;38109 B14400.162;23458 B14400.163;31250 B14400.164;31260 B14400.165;38109 B14400.166;31260 B14400.167;38109 B14400.168;38116 B14400.169;43722 B14400.170;43799 B14400.171;44116 B14400.172;44123 B14400.173;44530 B14400.174;44123 B14400.175;44530 B14400.176;44540 B14400.177;44728 B14400.178;44123 B14400.179;44530 B14400.180;44540 B14400.181;44728 B14400.182;44540 B14400.183;44728 B14400.184;44737 B14400.185;44783 B14400.186"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14448
end
end

/- ENReplay.Batches.Degree.B0226 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows14464

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12245 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-403179) 67108864, degreeTerms% "12245 1;12248 -1;23184 -1;23451 -1;30830 -3;31250 -3;37982 -3;38109 -3;43705 -1;43722 -1;44086 -1;44116 -1;44475 -3;44530 -3;44682 -3;44728 -3;44765 -1;44783 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12248 B14400.142;23184 B14400.187;23451 B14400.156;30830 B14400.188;31250 B14400.158;30830 B14400.189;31250 B14400.160;37982 B14400.190;38109 B14400.162;30830 B14400.191;31250 B14400.164;37982 B14400.192;38109 B14400.166;37982 B14400.193;38109 B14400.168;43705 B14400.194;43722 B14400.170;44086 B14400.221;44116 B14400.172;44475 B14400.196;44530 B14400.174;44475 B14400.197;44530 B14400.176;44682 B14400.198;44728 B14400.178;44475 B14400.199;44530 B14400.180;44682 B14400.200;44728 B14400.182;44682 B14400.201;44728 B14400.184;44765 B14400.202;44783 B14400.186"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12245 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-41883) 67108864, degreeTerms% "12245 1;12247 -1;23188 -1;23458 -1;30830 -1;31250 -1;30839 -2;31260 -2;37982 -2;38109 -2;37990 -1;38116 -1;43705 -1;43722 -1;44091 -1;44123 -1;44475 -1;44530 -1;44485 -2;44540 -2;44682 -2;44728 -2;44691 -1;44737 -1;44765 -1;44783 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12247 B14400.203;23188 B14400.204;23458 B14400.157;30830 B14400.188;31250 B14400.158;30839 B14400.205;31260 B14400.161;37982 B14400.190;38109 B14400.162;30839 B14400.206;31260 B14400.165;37982 B14400.192;38109 B14400.166;37990 B14400.207;38116 B14400.169;43705 B14400.194;43722 B14400.170;44091 B14400.208;44123 B14400.173;44475 B14400.196;44530 B14400.174;44485 B14400.209;44540 B14400.177;44682 B14400.198;44728 B14400.178;44485 B14400.210;44540 B14400.181;44682 B14400.200;44728 B14400.182;44691 B14400.211;44737 B14400.185;44765 B14400.202;44783 B14400.186"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-41883) 67108864, degreeTerms% "12245 1;12247 -1;23188 -1;23458 -1;30830 -1;31250 -1;30839 -2;31260 -2;37982 -2;38109 -2;37990 -1;38116 -1;43705 -1;43722 -1;44091 -1;44123 -1;44475 -1;44530 -1;44485 -2;44540 -2;44682 -2;44728 -2;44691 -1;44737 -1;44765 -1;44783 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def row3 : WeightedRow := ⟨mkRat (-41883) 67108864, degreeTerms% "12245 1;12247 -1;23188 -1;23458 -1;30830 -1;31250 -1;30839 -2;31260 -2;37982 -2;38109 -2;37990 -1;38116 -1;43705 -1;43722 -1;44091 -1;44123 -1;44475 -1;44530 -1;44485 -2;44540 -2;44682 -2;44728 -2;44691 -1;44737 -1;44765 -1;44783 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12245 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-109659) 4194304, degreeTerms% "12245 1;12246 -1;43646 -1;43799 -1;44086 -1;44116 -1;44091 -3;44123 -3;44475 -3;44530 -3;44485 -3;44540 -3;44682 -3;44728 -3;44691 -1;44737 -1;44765 -1;44783 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12246 B14400.142;43646 B14400.212;43799 B14400.171;44086 B14400.221;44116 B14400.172;44091 B14400.208;44123 B14400.173;44475 B14400.196;44530 B14400.174;44091 B14400.213;44123 B14400.175;44475 B14400.197;44530 B14400.176;44485 B14400.209;44540 B14400.177;44682 B14400.198;44728 B14400.178;44091 B14400.214;44123 B14400.179;44475 B14400.199;44530 B14400.180;44485 B14400.210;44540 B14400.181;44682 B14400.200;44728 B14400.182;44485 B14400.215;44540 B14400.183;44682 B14400.201;44728 B14400.184;44691 B14400.211;44737 B14400.185;44765 B14400.202;44783 B14400.186"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03771 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-238419) 16777216, degreeTerms% "03771 1;03773 -1;12255 -1;14407 -1;14441 -1;15707 -1;14459 -2;15714 -2;15760 -2;15894 -2;15778 -1;15900 -1;15924 -1;15934 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03773 B14400.125;12255 B14400.151;14407 B14400.143;14441 B14400.128;15707 B14400.129;14459 B14400.152;15714 B14400.145;15760 B14400.132;15894 B14400.133;14459 B14400.153;15714 B14400.147;15760 B14400.136;15894 B14400.137;15778 B14400.154;15900 B14400.149;15924 B14400.140;15934 B14400.141"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03771 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1098799) 67108864, degreeTerms% "03771 1;03777 -1;12243 -1;14407 -1;14406 -1;15707 -1;14428 -2;15714 -2;15712 -2;15894 -2;15746 -1;15900 -1;15898 -1;15934 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03777 B14400.125;12243 B14400.142;14406 B14400.127;14407 B14400.143;15707 B14400.129;14428 B14400.144;15712 B14400.131;15714 B14400.145;15894 B14400.133;14428 B14400.146;15712 B14400.135;15714 B14400.147;15894 B14400.137;15746 B14400.148;15898 B14400.139;15900 B14400.149;15934 B14400.141"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03771 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-355569) 33554432, degreeTerms% "03771 1;03774 -1;12253 -1;14441 -1;14406 -1;15707 -1;14456 -2;15760 -2;15712 -2;15894 -2;15775 -1;15924 -1;15898 -1;15934 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03774 B14400.125;12253 B14400.126;14406 B14400.127;14441 B14400.128;15707 B14400.129;14456 B14400.130;15712 B14400.131;15760 B14400.132;15894 B14400.133;14456 B14400.134;15712 B14400.135;15760 B14400.136;15894 B14400.137;15775 B14400.138;15898 B14400.139;15924 B14400.140;15934 B14400.141"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03771 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-327687) 16777216, degreeTerms% "03771 1;03772 -1;12279 -1;14459 -1;14428 -1;15714 -1;14456 -1;15760 -1;15712 -1;15894 -1;14488 -1;15778 -1;15746 -1;15900 -1;15775 -1;15924 -1;15898 -1;15934 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03772 B14400.217;12279 B14400.218;14428 B14400.144;14456 B14400.130;15712 B14400.131;14459 B14400.152;15714 B14400.145;15760 B14400.132;15894 B14400.133;14488 B14400.219;15746 B14400.148;15775 B14400.138;15898 B14400.139;15778 B14400.154;15900 B14400.149;15924 B14400.140;15934 B14400.141"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-327687) 16777216, degreeTerms% "03771 1;03772 -1;12279 -1;14459 -1;14428 -1;15714 -1;14456 -1;15760 -1;15712 -1;15894 -1;14488 -1;15778 -1;15746 -1;15900 -1;15775 -1;15924 -1;15898 -1;15934 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12250 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-323235) 67108864, degreeTerms% "12250 1;12255 -1;21613 -1;23452 -1;23459 -1;31251 -1;23462 -2;31252 -2;31262 -2;38110 -2;31265 -1;38111 -1;38118 -1;43723 -1;43806 -1;44119 -1;44126 -1;44534 -1;44128 -2;44535 -2;44544 -2;44732 -2;44546 -1;44733 -1;44741 -1;44787 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12255 B14400.142;21613 B14400.155;23452 B14400.156;23459 B14400.157;31251 B14400.158;23462 B14400.159;31252 B14400.160;31262 B14400.161;38110 B14400.162;23462 B14400.163;31252 B14400.164;31262 B14400.165;38110 B14400.166;31265 B14400.167;38111 B14400.168;38118 B14400.169;43723 B14400.170;43806 B14400.171;44119 B14400.172;44126 B14400.173;44534 B14400.174;44128 B14400.175;44535 B14400.176;44544 B14400.177;44732 B14400.178;44128 B14400.179;44535 B14400.180;44544 B14400.181;44732 B14400.182;44546 B14400.183;44733 B14400.184;44741 B14400.185;44787 B14400.186"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12250 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (8787) 16777216, degreeTerms% "12250 1;12254 -1;23183 -1;23452 -1;30831 -1;31251 -1;30832 -2;31252 -2;37983 -2;38110 -2;37984 -1;38111 -1;43706 -1;43723 -1;44085 -1;44119 -1;44479 -1;44534 -1;44480 -2;44535 -2;44686 -2;44732 -2;44687 -1;44733 -1;44769 -1;44787 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12254 B14400.142;23183 B14400.225;23452 B14400.156;30831 B14400.188;31251 B14400.158;30832 B14400.189;31252 B14400.160;37983 B14400.190;38110 B14400.162;30832 B14400.191;31252 B14400.164;37983 B14400.192;38110 B14400.166;37984 B14400.193;38111 B14400.168;43706 B14400.194;43723 B14400.170;44085 B14400.195;44119 B14400.172;44479 B14400.196;44534 B14400.174;44480 B14400.197;44535 B14400.176;44686 B14400.198;44732 B14400.178;44480 B14400.199;44535 B14400.180;44686 B14400.200;44732 B14400.182;44687 B14400.201;44733 B14400.184;44769 B14400.202;44787 B14400.186"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12250 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-159861) 67108864, degreeTerms% "12250 1;12253 -1;23189 -1;23459 -1;30831 -1;31251 -1;30841 -2;31262 -2;37983 -2;38110 -2;37992 -1;38118 -1;43706 -1;43723 -1;44094 -1;44126 -1;44479 -1;44534 -1;44489 -2;44544 -2;44686 -2;44732 -2;44695 -1;44741 -1;44769 -1;44787 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12253 B14400.142;23189 B14400.204;23459 B14400.157;30831 B14400.188;31251 B14400.158;30841 B14400.205;31262 B14400.161;37983 B14400.190;38110 B14400.162;30841 B14400.206;31262 B14400.165;37983 B14400.192;38110 B14400.166;37992 B14400.207;38118 B14400.169;43706 B14400.194;43723 B14400.170;44094 B14400.226;44126 B14400.173;44479 B14400.196;44534 B14400.174;44489 B14400.209;44544 B14400.177;44686 B14400.198;44732 B14400.178;44489 B14400.210;44544 B14400.181;44686 B14400.200;44732 B14400.182;44695 B14400.211;44741 B14400.185;44769 B14400.202;44787 B14400.186"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12250 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-678673) 67108864, degreeTerms% "12250 1;12252 -1;23192 -1;23462 -1;30832 -1;31252 -1;30841 -1;31262 -1;37983 -1;38110 -1;30844 -1;31265 -1;37984 -1;38111 -1;37992 -1;38118 -1;43706 -1;43723 -1;44096 -1;44128 -1;44480 -1;44535 -1;44489 -1;44544 -1;44686 -1;44732 -1;44491 -1;44546 -1;44687 -1;44733 -1;44695 -1;44741 -1;44769 -1;44787 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12252 B14400.222;23192 B14400.223;23462 B14400.159;30832 B14400.189;31252 B14400.160;30841 B14400.205;31262 B14400.161;37983 B14400.190;38110 B14400.162;30844 B14400.224;31265 B14400.167;37984 B14400.193;38111 B14400.168;37992 B14400.207;38118 B14400.169;43706 B14400.194;43723 B14400.170;44096 B14400.213;44128 B14400.175;44480 B14400.197;44535 B14400.176;44489 B14400.209;44544 B14400.177;44686 B14400.198;44732 B14400.178;44491 B14400.215;44546 B14400.183;44687 B14400.201;44733 B14400.184;44695 B14400.211;44741 B14400.185;44769 B14400.202;44787 B14400.186"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-678673) 67108864, degreeTerms% "12250 1;12252 -1;23192 -1;23462 -1;30832 -1;31252 -1;30841 -1;31262 -1;37983 -1;38110 -1;30844 -1;31265 -1;37984 -1;38111 -1;37992 -1;38118 -1;43706 -1;43723 -1;44096 -1;44128 -1;44480 -1;44535 -1;44489 -1;44544 -1;44686 -1;44732 -1;44491 -1;44546 -1;44687 -1;44733 -1;44695 -1;44741 -1;44769 -1;44787 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12250 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-90855) 8388608, degreeTerms% "12250 1;12251 -1;43653 -1;43806 -1;44085 -1;44119 -1;44094 -1;44126 -1;44479 -1;44534 -1;44096 -2;44128 -2;44480 -2;44535 -2;44489 -2;44544 -2;44686 -2;44732 -2;44491 -1;44546 -1;44687 -1;44733 -1;44695 -1;44741 -1;44769 -1;44787 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12251 B14400.142;43653 B14400.212;43806 B14400.171;44085 B14400.195;44119 B14400.172;44094 B14400.226;44126 B14400.173;44479 B14400.196;44534 B14400.174;44096 B14400.213;44128 B14400.175;44480 B14400.197;44535 B14400.176;44489 B14400.209;44544 B14400.177;44686 B14400.198;44732 B14400.178;44096 B14400.214;44128 B14400.179;44480 B14400.199;44535 B14400.180;44489 B14400.210;44544 B14400.181;44686 B14400.200;44732 B14400.182;44491 B14400.215;44546 B14400.183;44687 B14400.201;44733 B14400.184;44695 B14400.211;44741 B14400.185;44769 B14400.202;44787 B14400.186"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14464
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14480

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03782 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1384539) 33554432, degreeTerms% "03782 1;03784 -1;12261 -1;14418 -1;14446 -2;15727 -2;15726 -1;15904 -1;14465 -1;15737 -1;15765 -2;15910 -2;15909 -1;15938 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03784 B14400.125;12261 B14400.227;14446 B14400.144;14446 B14400.130;15726 B14400.131;14418 B14400.152;15727 B14400.228;15727 B14400.229;15904 B14400.133;14465 B14400.230;15765 B14400.148;15765 B14400.138;15909 B14400.139;15737 B14400.154;15910 B14400.231;15910 B14400.232;15938 B14400.141"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03782 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2925541) 67108864, degreeTerms% "03782 1;03785 -1;12260 -1;14418 -1;14445 -2;15727 -2;15725 -1;15904 -1;14463 -1;15737 -1;15763 -2;15910 -2;15907 -1;15938 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03785 B14400.125;12260 B14400.233;14445 B14400.143;14445 B14400.128;15725 B14400.129;14418 B14400.152;15727 B14400.228;15727 B14400.229;15904 B14400.133;14463 B14400.234;15763 B14400.147;15763 B14400.136;15907 B14400.137;15737 B14400.154;15910 B14400.231;15910 B14400.232;15938 B14400.141"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03782 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-130449) 8388608, degreeTerms% "03782 1;03786 -1;12259 -1;14446 -1;14445 -1;15727 -1;14417 -1;15726 -1;15725 -1;15904 -1;14462 -1;15765 -1;15763 -1;15910 -1;15735 -1;15909 -1;15907 -1;15938 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03786 B14400.235;12259 B14400.142;14417 B14400.127;14445 B14400.143;15725 B14400.129;14446 B14400.144;15726 B14400.131;15727 B14400.228;15904 B14400.133;14462 B14400.146;15735 B14400.135;15763 B14400.147;15907 B14400.137;15765 B14400.148;15909 B14400.139;15910 B14400.231;15938 B14400.141"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-130449) 8388608, degreeTerms% "03782 1;03786 -1;12259 -1;14446 -1;14445 -1;15727 -1;14417 -1;15726 -1;15725 -1;15904 -1;14462 -1;15765 -1;15763 -1;15910 -1;15735 -1;15909 -1;15907 -1;15938 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03782 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-396631) 67108864, degreeTerms% "03782 1;03783 -1;12284 -1;14465 -1;14463 -1;15737 -1;14462 -2;15765 -2;15763 -2;15910 -2;15735 -1;15909 -1;15907 -1;15938 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03783 B14400.125;12284 B14400.236;14462 B14400.146;14462 B14400.134;15735 B14400.135;14463 B14400.234;15763 B14400.147;15763 B14400.136;15907 B14400.137;14465 B14400.230;15765 B14400.148;15765 B14400.138;15909 B14400.139;15737 B14400.154;15910 B14400.231;15910 B14400.232;15938 B14400.141"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12256 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2357) 67108864, degreeTerms% "12256 1;12261 -1;21614 -1;23454 -1;23460 -2;31254 -2;31261 -1;38112 -1;23463 -1;31256 -1;31263 -2;38113 -2;38117 -1;43724 -1;43807 -1;44120 -1;44127 -2;44536 -2;44543 -1;44734 -1;44129 -1;44537 -1;44545 -2;44735 -2;44740 -1;44788 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12261 B14400.142;21614 B14400.155;23454 B14400.156;23460 B14400.157;31254 B14400.158;23460 B14400.159;31254 B14400.160;31261 B14400.161;38112 B14400.162;23463 B14400.163;31256 B14400.164;31263 B14400.165;38113 B14400.166;31263 B14400.167;38113 B14400.168;38117 B14400.169;43724 B14400.170;43807 B14400.171;44120 B14400.172;44127 B14400.173;44536 B14400.174;44127 B14400.175;44536 B14400.176;44543 B14400.177;44734 B14400.178;44129 B14400.179;44537 B14400.180;44545 B14400.181;44735 B14400.182;44545 B14400.183;44735 B14400.184;44740 B14400.185;44788 B14400.186"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12256 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-338591) 67108864, degreeTerms% "12256 1;12260 -1;23185 -1;23454 -1;30834 -2;31254 -2;37986 -1;38112 -1;30836 -1;31256 -1;37987 -2;38113 -2;43708 -1;43724 -1;44088 -1;44120 -1;44481 -2;44536 -2;44688 -1;44734 -1;44482 -1;44537 -1;44689 -2;44735 -2;44770 -1;44788 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12260 B14400.142;23185 B14400.187;23454 B14400.156;30834 B14400.188;31254 B14400.158;30834 B14400.189;31254 B14400.160;37986 B14400.190;38112 B14400.162;30836 B14400.191;31256 B14400.164;37987 B14400.192;38113 B14400.166;37987 B14400.193;38113 B14400.168;43708 B14400.194;43724 B14400.170;44088 B14400.195;44120 B14400.172;44481 B14400.196;44536 B14400.174;44481 B14400.197;44536 B14400.176;44688 B14400.198;44734 B14400.178;44482 B14400.199;44537 B14400.180;44689 B14400.200;44735 B14400.182;44689 B14400.201;44735 B14400.184;44770 B14400.202;44788 B14400.186"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12256 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-25421) 33554432, degreeTerms% "12256 1;12259 -1;23190 -1;23460 -1;30834 -1;31254 -1;30840 -1;31261 -1;37986 -1;38112 -1;30842 -1;31263 -1;37987 -1;38113 -1;37991 -1;38117 -1;43708 -1;43724 -1;44095 -1;44127 -1;44481 -1;44536 -1;44488 -1;44543 -1;44688 -1;44734 -1;44490 -1;44545 -1;44689 -1;44735 -1;44694 -1;44740 -1;44770 -1;44788 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12259 B14400.237;23190 B14400.204;23460 B14400.157;30834 B14400.188;31254 B14400.158;30840 B14400.205;31261 B14400.161;37986 B14400.190;38112 B14400.162;30842 B14400.206;31263 B14400.165;37987 B14400.192;38113 B14400.166;37991 B14400.207;38117 B14400.169;43708 B14400.194;43724 B14400.170;44095 B14400.238;44127 B14400.173;44481 B14400.196;44536 B14400.174;44488 B14400.209;44543 B14400.177;44688 B14400.198;44734 B14400.178;44490 B14400.210;44545 B14400.181;44689 B14400.200;44735 B14400.182;44694 B14400.211;44740 B14400.185;44770 B14400.202;44788 B14400.186"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-25421) 33554432, degreeTerms% "12256 1;12259 -1;23190 -1;23460 -1;30834 -1;31254 -1;30840 -1;31261 -1;37986 -1;38112 -1;30842 -1;31263 -1;37987 -1;38113 -1;37991 -1;38117 -1;43708 -1;43724 -1;44095 -1;44127 -1;44481 -1;44536 -1;44488 -1;44543 -1;44688 -1;44734 -1;44490 -1;44545 -1;44689 -1;44735 -1;44694 -1;44740 -1;44770 -1;44788 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12256 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-856113) 67108864, degreeTerms% "12256 1;12258 -1;23193 -1;23463 -1;30836 -1;31256 -1;30842 -2;31263 -2;37987 -2;38113 -2;37991 -1;38117 -1;43708 -1;43724 -1;44097 -1;44129 -1;44482 -1;44537 -1;44490 -2;44545 -2;44689 -2;44735 -2;44694 -1;44740 -1;44770 -1;44788 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12258 B14400.142;23193 B14400.239;23463 B14400.163;30836 B14400.191;31256 B14400.164;30842 B14400.206;31263 B14400.165;37987 B14400.192;38113 B14400.166;30842 B14400.224;31263 B14400.167;37987 B14400.193;38113 B14400.168;37991 B14400.207;38117 B14400.169;43708 B14400.194;43724 B14400.170;44097 B14400.214;44129 B14400.179;44482 B14400.199;44537 B14400.180;44490 B14400.210;44545 B14400.181;44689 B14400.200;44735 B14400.182;44490 B14400.215;44545 B14400.183;44689 B14400.201;44735 B14400.184;44694 B14400.211;44740 B14400.185;44770 B14400.202;44788 B14400.186"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12256 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (59879) 8388608, degreeTerms% "12256 1;12257 -1;43654 -1;43807 -1;44088 -1;44120 -1;44095 -2;44127 -2;44481 -2;44536 -2;44488 -1;44543 -1;44688 -1;44734 -1;44097 -1;44129 -1;44482 -1;44537 -1;44490 -2;44545 -2;44689 -2;44735 -2;44694 -1;44740 -1;44770 -1;44788 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12257 B14400.142;43654 B14400.212;43807 B14400.171;44088 B14400.195;44120 B14400.172;44095 B14400.238;44127 B14400.173;44481 B14400.196;44536 B14400.174;44095 B14400.240;44127 B14400.175;44481 B14400.197;44536 B14400.176;44488 B14400.209;44543 B14400.177;44688 B14400.198;44734 B14400.178;44097 B14400.214;44129 B14400.179;44482 B14400.199;44537 B14400.180;44490 B14400.210;44545 B14400.181;44689 B14400.200;44735 B14400.182;44490 B14400.215;44545 B14400.183;44689 B14400.201;44735 B14400.184;44694 B14400.211;44740 B14400.185;44770 B14400.202;44788 B14400.186"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12262 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (19295) 1048576, degreeTerms% "12262 1;12265 -1;21615 -1;23469 -4;31272 -6;38120 -4;43725 -1;43798 -1;44130 -4;44547 -6;44742 -4;44789 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12265 B14400.142;21615 B14400.155;23469 B14400.156;23469 B14400.157;31272 B14400.158;23469 B14400.159;31272 B14400.160;31272 B14400.161;38120 B14400.162;23469 B14400.163;31272 B14400.164;31272 B14400.165;38120 B14400.166;31272 B14400.167;38120 B14400.168;38120 B14400.169;43725 B14400.170;43798 B14400.171;44130 B14400.172;44130 B14400.173;44547 B14400.174;44130 B14400.175;44547 B14400.176;44547 B14400.177;44742 B14400.178;44130 B14400.179;44547 B14400.180;44547 B14400.181;44742 B14400.182;44547 B14400.183;44742 B14400.184;44742 B14400.185;44789 B14400.186"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12262 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-378869) 67108864, degreeTerms% "12262 1;12264 -1;23194 -1;23469 -1;30845 -3;31272 -3;37994 -3;38120 -3;43710 -1;43725 -1;44098 -1;44130 -1;44492 -3;44547 -3;44696 -3;44742 -3;44771 -1;44789 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12264 B14400.241;23194 B14400.187;23469 B14400.156;30845 B14400.188;31272 B14400.158;30845 B14400.189;31272 B14400.160;37994 B14400.190;38120 B14400.162;30845 B14400.191;31272 B14400.164;37994 B14400.192;38120 B14400.166;37994 B14400.193;38120 B14400.168;43710 B14400.194;43725 B14400.170;44098 B14400.221;44130 B14400.172;44492 B14400.196;44547 B14400.174;44492 B14400.197;44547 B14400.176;44696 B14400.198;44742 B14400.178;44492 B14400.199;44547 B14400.180;44696 B14400.200;44742 B14400.182;44696 B14400.201;44742 B14400.184;44771 B14400.202;44789 B14400.186"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-378869) 67108864, degreeTerms% "12262 1;12264 -1;23194 -1;23469 -1;30845 -3;31272 -3;37994 -3;38120 -3;43710 -1;43725 -1;44098 -1;44130 -1;44492 -3;44547 -3;44696 -3;44742 -3;44771 -1;44789 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def row14 : WeightedRow := ⟨mkRat (-378869) 67108864, degreeTerms% "12262 1;12264 -1;23194 -1;23469 -1;30845 -3;31272 -3;37994 -3;38120 -3;43710 -1;43725 -1;44098 -1;44130 -1;44492 -3;44547 -3;44696 -3;44742 -3;44771 -1;44789 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def row15 : WeightedRow := ⟨mkRat (-378869) 67108864, degreeTerms% "12262 1;12264 -1;23194 -1;23469 -1;30845 -3;31272 -3;37994 -3;38120 -3;43710 -1;43725 -1;44098 -1;44130 -1;44492 -3;44547 -3;44696 -3;44742 -3;44771 -1;44789 -1"⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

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

end EN.Certificate.ReplayDegreeRows.Rows14480
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14496

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12262 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2124241) 67108864, degreeTerms% "12262 1;12263 -1;43644 -1;43798 -1;44098 -4;44130 -4;44492 -6;44547 -6;44696 -4;44742 -4;44771 -1;44789 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12263 B14400.142;43644 B14400.212;43798 B14400.171;44098 B14400.221;44130 B14400.172;44098 B14400.208;44130 B14400.173;44492 B14400.196;44547 B14400.174;44098 B14400.213;44130 B14400.175;44492 B14400.197;44547 B14400.176;44492 B14400.209;44547 B14400.177;44696 B14400.198;44742 B14400.178;44098 B14400.214;44130 B14400.179;44492 B14400.199;44547 B14400.180;44492 B14400.210;44547 B14400.181;44696 B14400.200;44742 B14400.182;44492 B14400.215;44547 B14400.183;44696 B14400.201;44742 B14400.184;44696 B14400.211;44742 B14400.185;44771 B14400.202;44789 B14400.186"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12266 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-484733) 67108864, degreeTerms% "12266 1;12270 -1;21617 -1;23470 -2;31273 -1;23472 -2;31274 -4;38121 -2;31276 -1;38122 -2;43726 -1;43802 -1;44133 -2;44550 -1;44134 -2;44551 -4;44745 -2;44552 -1;44746 -2;44791 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12270 B14400.142;21617 B14400.155;23470 B14400.156;23470 B14400.157;31273 B14400.158;23472 B14400.159;31274 B14400.160;31274 B14400.161;38121 B14400.162;23472 B14400.163;31274 B14400.164;31274 B14400.165;38121 B14400.166;31276 B14400.167;38122 B14400.168;38122 B14400.169;43726 B14400.170;43802 B14400.171;44133 B14400.172;44133 B14400.173;44550 B14400.174;44134 B14400.175;44551 B14400.176;44551 B14400.177;44745 B14400.178;44134 B14400.179;44551 B14400.180;44551 B14400.181;44745 B14400.182;44552 B14400.183;44746 B14400.184;44746 B14400.185;44791 B14400.186"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12266 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-111717) 33554432, degreeTerms% "12266 1;12269 -1;23191 -1;23470 -1;30846 -1;31273 -1;30847 -2;31274 -2;37995 -2;38121 -2;37996 -1;38122 -1;43711 -1;43726 -1;44092 -1;44133 -1;44495 -1;44550 -1;44496 -2;44551 -2;44699 -2;44745 -2;44700 -1;44746 -1;44773 -1;44791 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12269 B14400.220;23191 B14400.225;23470 B14400.156;30846 B14400.188;31273 B14400.158;30847 B14400.189;31274 B14400.160;37995 B14400.190;38121 B14400.162;30847 B14400.191;31274 B14400.164;37995 B14400.192;38121 B14400.166;37996 B14400.193;38122 B14400.168;43711 B14400.194;43726 B14400.170;44092 B14400.195;44133 B14400.172;44495 B14400.196;44550 B14400.174;44496 B14400.197;44551 B14400.176;44699 B14400.198;44745 B14400.178;44496 B14400.199;44551 B14400.180;44699 B14400.200;44745 B14400.182;44700 B14400.201;44746 B14400.184;44773 B14400.202;44791 B14400.186"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-111717) 33554432, degreeTerms% "12266 1;12269 -1;23191 -1;23470 -1;30846 -1;31273 -1;30847 -2;31274 -2;37995 -2;38121 -2;37996 -1;38122 -1;43711 -1;43726 -1;44092 -1;44133 -1;44495 -1;44550 -1;44496 -2;44551 -2;44699 -2;44745 -2;44700 -1;44746 -1;44773 -1;44791 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12266 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (118377) 33554432, degreeTerms% "12266 1;12268 -1;23196 -1;23472 -1;30847 -2;31274 -2;37995 -1;38121 -1;30849 -1;31276 -1;37996 -2;38122 -2;43711 -1;43726 -1;44101 -1;44134 -1;44496 -2;44551 -2;44699 -1;44745 -1;44497 -1;44552 -1;44700 -2;44746 -2;44773 -1;44791 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12268 B14400.222;23196 B14400.223;23472 B14400.159;30847 B14400.189;31274 B14400.160;30847 B14400.205;31274 B14400.161;37995 B14400.190;38121 B14400.162;30849 B14400.224;31276 B14400.167;37996 B14400.193;38122 B14400.168;37996 B14400.207;38122 B14400.169;43711 B14400.194;43726 B14400.170;44101 B14400.213;44134 B14400.175;44496 B14400.197;44551 B14400.176;44496 B14400.209;44551 B14400.177;44699 B14400.198;44745 B14400.178;44497 B14400.215;44552 B14400.183;44700 B14400.201;44746 B14400.184;44700 B14400.211;44746 B14400.185;44773 B14400.202;44791 B14400.186"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (118377) 33554432, degreeTerms% "12266 1;12268 -1;23196 -1;23472 -1;30847 -2;31274 -2;37995 -1;38121 -1;30849 -1;31276 -1;37996 -2;38122 -2;43711 -1;43726 -1;44101 -1;44134 -1;44496 -2;44551 -2;44699 -1;44745 -1;44497 -1;44552 -1;44700 -2;44746 -2;44773 -1;44791 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12266 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (99365) 16777216, degreeTerms% "12266 1;12267 -1;43647 -1;43802 -1;44092 -2;44133 -2;44495 -1;44550 -1;44101 -2;44134 -2;44496 -4;44551 -4;44699 -2;44745 -2;44497 -1;44552 -1;44700 -2;44746 -2;44773 -1;44791 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12267 B14400.142;43647 B14400.212;43802 B14400.171;44092 B14400.195;44133 B14400.172;44092 B14400.226;44133 B14400.173;44495 B14400.196;44550 B14400.174;44101 B14400.213;44134 B14400.175;44496 B14400.197;44551 B14400.176;44496 B14400.209;44551 B14400.177;44699 B14400.198;44745 B14400.178;44101 B14400.214;44134 B14400.179;44496 B14400.199;44551 B14400.180;44496 B14400.210;44551 B14400.181;44699 B14400.200;44745 B14400.182;44497 B14400.215;44552 B14400.183;44700 B14400.201;44746 B14400.184;44700 B14400.211;44746 B14400.185;44773 B14400.202;44791 B14400.186"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03760 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-7654715) 67108864, degreeTerms% "03760 1;03761 -1;12275 -1;14423 -2;15702 -1;14485 -2;15742 -4;15889 -2;15797 -1;15914 -2;15930 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03761 B14400.125;12275 B14400.236;14423 B14400.146;14423 B14400.134;15702 B14400.135;14485 B14400.153;15742 B14400.147;15742 B14400.136;15889 B14400.137;14485 B14400.219;15742 B14400.148;15742 B14400.138;15889 B14400.139;15797 B14400.154;15914 B14400.149;15914 B14400.140;15930 B14400.242"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03760 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1159419) 67108864, degreeTerms% "03760 1;03764 -1;12237 -1;14423 -1;14401 -1;15702 -1;14421 -2;15742 -2;15701 -2;15889 -2;15740 -1;15914 -1;15888 -1;15930 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03764 B14400.235;12237 B14400.142;14401 B14400.127;14421 B14400.143;15701 B14400.129;14421 B14400.144;15701 B14400.131;15740 B14400.145;15888 B14400.243;14423 B14400.146;15702 B14400.135;15742 B14400.147;15889 B14400.137;15742 B14400.148;15889 B14400.139;15914 B14400.149;15930 B14400.242"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1159419) 67108864, degreeTerms% "03760 1;03764 -1;12237 -1;14423 -1;14401 -1;15702 -1;14421 -2;15742 -2;15701 -2;15889 -2;15740 -1;15914 -1;15888 -1;15930 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03760 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-916055) 67108864, degreeTerms% "03760 1;03762 -1;12273 -1;14485 -1;14421 -2;15742 -2;15701 -1;15889 -1;14483 -1;15797 -1;15740 -2;15914 -2;15888 -1;15930 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03762 B14400.244;12273 B14400.151;14421 B14400.143;14421 B14400.128;15701 B14400.129;14483 B14400.152;15740 B14400.145;15740 B14400.132;15888 B14400.243;14485 B14400.153;15742 B14400.147;15742 B14400.136;15889 B14400.137;15797 B14400.154;15914 B14400.149;15914 B14400.140;15930 B14400.242"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-916055) 67108864, degreeTerms% "03760 1;03762 -1;12273 -1;14485 -1;14421 -2;15742 -2;15701 -1;15889 -1;14483 -1;15797 -1;15740 -2;15914 -2;15888 -1;15930 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12271 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1468431) 16777216, degreeTerms% "12271 1;12275 -1;21618 -1;23473 -2;31277 -1;23480 -2;31281 -4;38123 -2;31291 -1;38127 -2;43727 -1;43810 -1;44142 -2;44564 -1;44146 -2;44567 -4;44757 -2;44572 -1;44761 -2;44792 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12275 B14400.142;21618 B14400.155;23473 B14400.156;23473 B14400.157;31277 B14400.158;23480 B14400.159;31281 B14400.160;31281 B14400.161;38123 B14400.162;23480 B14400.163;31281 B14400.164;31281 B14400.165;38123 B14400.166;31291 B14400.167;38127 B14400.168;38127 B14400.169;43727 B14400.170;43810 B14400.171;44142 B14400.172;44142 B14400.173;44564 B14400.174;44146 B14400.175;44567 B14400.176;44567 B14400.177;44757 B14400.178;44146 B14400.179;44567 B14400.180;44567 B14400.181;44757 B14400.182;44572 B14400.183;44761 B14400.184;44761 B14400.185;44792 B14400.186"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12271 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (748105) 67108864, degreeTerms% "12271 1;12274 -1;23186 -1;23473 -1;30850 -1;31277 -1;30854 -2;31281 -2;37998 -2;38123 -2;38004 -1;38127 -1;43713 -1;43727 -1;44089 -1;44142 -1;44509 -1;44564 -1;44512 -2;44567 -2;44711 -2;44757 -2;44715 -1;44761 -1;44774 -1;44792 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12274 B14400.220;23186 B14400.225;23473 B14400.156;30850 B14400.188;31277 B14400.158;30854 B14400.189;31281 B14400.160;37998 B14400.190;38123 B14400.162;30854 B14400.191;31281 B14400.164;37998 B14400.192;38123 B14400.166;38004 B14400.193;38127 B14400.168;43713 B14400.194;43727 B14400.170;44089 B14400.195;44142 B14400.172;44509 B14400.196;44564 B14400.174;44512 B14400.197;44567 B14400.176;44711 B14400.198;44757 B14400.178;44512 B14400.199;44567 B14400.180;44711 B14400.200;44757 B14400.182;44715 B14400.201;44761 B14400.184;44774 B14400.202;44792 B14400.186"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (748105) 67108864, degreeTerms% "12271 1;12274 -1;23186 -1;23473 -1;30850 -1;31277 -1;30854 -2;31281 -2;37998 -2;38123 -2;38004 -1;38127 -1;43713 -1;43727 -1;44089 -1;44142 -1;44509 -1;44564 -1;44512 -2;44567 -2;44711 -2;44757 -2;44715 -1;44761 -1;44774 -1;44792 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12271 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (504179) 67108864, degreeTerms% "12271 1;12273 -1;23197 -1;23480 -1;30854 -2;31281 -2;37998 -1;38123 -1;30864 -1;31291 -1;38004 -2;38127 -2;43713 -1;43727 -1;44104 -1;44146 -1;44512 -2;44567 -2;44711 -1;44757 -1;44517 -1;44572 -1;44715 -2;44761 -2;44774 -1;44792 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12273 B14400.222;23197 B14400.223;23480 B14400.159;30854 B14400.189;31281 B14400.160;30854 B14400.205;31281 B14400.161;37998 B14400.190;38123 B14400.162;30864 B14400.224;31291 B14400.167;38004 B14400.193;38127 B14400.168;38004 B14400.207;38127 B14400.169;43713 B14400.194;43727 B14400.170;44104 B14400.245;44146 B14400.175;44512 B14400.197;44567 B14400.176;44512 B14400.209;44567 B14400.177;44711 B14400.198;44757 B14400.178;44517 B14400.215;44572 B14400.183;44715 B14400.201;44761 B14400.184;44715 B14400.211;44761 B14400.185;44774 B14400.202;44792 B14400.186"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14496
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14512

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12271 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (504179) 67108864, degreeTerms% "12271 1;12273 -1;23197 -1;23480 -1;30854 -2;31281 -2;37998 -1;38123 -1;30864 -1;31291 -1;38004 -2;38127 -2;43713 -1;43727 -1;44104 -1;44146 -1;44512 -2;44567 -2;44711 -1;44757 -1;44517 -1;44572 -1;44715 -2;44761 -2;44774 -1;44792 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12273 B14400.222;23197 B14400.223;23480 B14400.159;30854 B14400.189;31281 B14400.160;30854 B14400.205;31281 B14400.161;37998 B14400.190;38123 B14400.162;30864 B14400.224;31291 B14400.167;38004 B14400.193;38127 B14400.168;38004 B14400.207;38127 B14400.169;43713 B14400.194;43727 B14400.170;44104 B14400.245;44146 B14400.175;44512 B14400.197;44567 B14400.176;44512 B14400.209;44567 B14400.177;44711 B14400.198;44757 B14400.178;44517 B14400.215;44572 B14400.183;44715 B14400.201;44761 B14400.184;44715 B14400.211;44761 B14400.185;44774 B14400.202;44792 B14400.186"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12271 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-94011) 33554432, degreeTerms% "12271 1;12272 -1;43655 -1;43810 -1;44089 -2;44142 -2;44509 -1;44564 -1;44104 -2;44146 -2;44512 -4;44567 -4;44711 -2;44757 -2;44517 -1;44572 -1;44715 -2;44761 -2;44774 -1;44792 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12272 B14400.142;43655 B14400.212;43810 B14400.171;44089 B14400.195;44142 B14400.172;44089 B14400.226;44142 B14400.173;44509 B14400.196;44564 B14400.174;44104 B14400.245;44146 B14400.175;44512 B14400.197;44567 B14400.176;44512 B14400.209;44567 B14400.177;44711 B14400.198;44757 B14400.178;44104 B14400.246;44146 B14400.179;44512 B14400.199;44567 B14400.180;44512 B14400.210;44567 B14400.181;44711 B14400.200;44757 B14400.182;44517 B14400.215;44572 B14400.183;44715 B14400.201;44761 B14400.184;44715 B14400.211;44761 B14400.185;44774 B14400.202;44792 B14400.186"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03768 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-823893) 67108864, degreeTerms% "03768 1;03769 -1;12281 -1;14429 -1;14458 -2;15713 -2;15759 -1;15893 -1;14490 -1;15747 -1;15777 -2;15899 -2;15923 -1;15933 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03769 B14400.125;12281 B14400.236;14429 B14400.146;14458 B14400.134;15713 B14400.135;14458 B14400.153;15713 B14400.147;15759 B14400.136;15893 B14400.137;14490 B14400.219;15747 B14400.148;15777 B14400.138;15899 B14400.139;15777 B14400.154;15899 B14400.149;15923 B14400.140;15933 B14400.242"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03768 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-115887) 16777216, degreeTerms% "03768 1;03776 -1;12242 -1;14429 -1;14405 -2;15713 -2;15706 -1;15893 -1;14427 -1;15747 -1;15711 -2;15899 -2;15892 -1;15933 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03776 B14400.125;12242 B14400.142;14405 B14400.127;14405 B14400.143;15706 B14400.129;14427 B14400.144;15711 B14400.131;15711 B14400.145;15892 B14400.243;14429 B14400.146;15713 B14400.135;15713 B14400.147;15893 B14400.137;15747 B14400.148;15899 B14400.139;15899 B14400.149;15933 B14400.242"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03768 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-54471) 8388608, degreeTerms% "03768 1;03772 -1;12252 -1;14458 -1;14405 -1;15713 -1;14439 -1;15759 -1;15706 -1;15893 -1;14455 -1;15777 -1;15711 -1;15899 -1;15757 -1;15923 -1;15892 -1;15933 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03772 B14400.216;12252 B14400.126;14405 B14400.127;14439 B14400.128;15706 B14400.129;14455 B14400.130;15711 B14400.131;15757 B14400.132;15892 B14400.243;14458 B14400.134;15713 B14400.135;15759 B14400.136;15893 B14400.137;15777 B14400.138;15899 B14400.139;15923 B14400.140;15933 B14400.242"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-54471) 8388608, degreeTerms% "03768 1;03772 -1;12252 -1;14458 -1;14405 -1;15713 -1;14439 -1;15759 -1;15706 -1;15893 -1;14455 -1;15777 -1;15711 -1;15899 -1;15757 -1;15923 -1;15892 -1;15933 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03768 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1498619) 67108864, degreeTerms% "03768 1;03770 -1;12278 -1;14490 -1;14427 -1;15747 -1;14455 -2;15777 -2;15711 -2;15899 -2;15757 -1;15923 -1;15892 -1;15933 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03770 B14400.125;12278 B14400.218;14427 B14400.144;14455 B14400.130;15711 B14400.131;14455 B14400.152;15711 B14400.145;15757 B14400.132;15892 B14400.243;14490 B14400.219;15747 B14400.148;15777 B14400.138;15899 B14400.139;15777 B14400.154;15899 B14400.149;15923 B14400.140;15933 B14400.242"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12276 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1363881) 67108864, degreeTerms% "12276 1;12281 -1;21619 -1;23474 -1;23476 -2;31278 -2;31284 -1;38124 -1;23481 -1;31282 -1;31287 -2;38125 -2;38129 -1;43728 -1;43811 -1;44143 -1;44144 -2;44565 -2;44569 -1;44758 -1;44147 -1;44568 -1;44571 -2;44759 -2;44762 -1;44793 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12281 B14400.142;21619 B14400.155;23474 B14400.156;23476 B14400.157;31278 B14400.158;23476 B14400.159;31278 B14400.160;31284 B14400.161;38124 B14400.162;23481 B14400.163;31282 B14400.164;31287 B14400.165;38125 B14400.166;31287 B14400.167;38125 B14400.168;38129 B14400.169;43728 B14400.170;43811 B14400.171;44143 B14400.172;44144 B14400.173;44565 B14400.174;44144 B14400.175;44565 B14400.176;44569 B14400.177;44758 B14400.178;44147 B14400.179;44568 B14400.180;44571 B14400.181;44759 B14400.182;44571 B14400.183;44759 B14400.184;44762 B14400.185;44793 B14400.186"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12276 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1011757) 67108864, degreeTerms% "12276 1;12280 -1;23187 -1;23474 -1;30851 -2;31278 -2;37999 -1;38124 -1;30855 -1;31282 -1;38000 -2;38125 -2;43714 -1;43728 -1;44090 -1;44143 -1;44510 -2;44565 -2;44712 -1;44758 -1;44513 -1;44568 -1;44713 -2;44759 -2;44775 -1;44793 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12280 B14400.142;23187 B14400.225;23474 B14400.156;30851 B14400.188;31278 B14400.158;30851 B14400.189;31278 B14400.160;37999 B14400.190;38124 B14400.162;30855 B14400.191;31282 B14400.164;38000 B14400.192;38125 B14400.166;38000 B14400.193;38125 B14400.168;43714 B14400.194;43728 B14400.170;44090 B14400.195;44143 B14400.172;44510 B14400.196;44565 B14400.174;44510 B14400.197;44565 B14400.176;44712 B14400.198;44758 B14400.178;44513 B14400.199;44568 B14400.180;44713 B14400.200;44759 B14400.182;44713 B14400.201;44759 B14400.184;44775 B14400.202;44793 B14400.186"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12276 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-515597) 67108864, degreeTerms% "12276 1;12279 -1;23192 -1;23476 -1;30851 -1;31278 -1;30857 -1;31284 -1;37999 -1;38124 -1;30860 -1;31287 -1;38000 -1;38125 -1;38006 -1;38129 -1;43714 -1;43728 -1;44096 -1;44144 -1;44510 -1;44565 -1;44514 -1;44569 -1;44712 -1;44758 -1;44516 -1;44571 -1;44713 -1;44759 -1;44716 -1;44762 -1;44775 -1;44793 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12279 B14400.237;23192 B14400.247;23476 B14400.157;30851 B14400.188;31278 B14400.158;30857 B14400.205;31284 B14400.161;37999 B14400.190;38124 B14400.162;30860 B14400.206;31287 B14400.165;38000 B14400.192;38125 B14400.166;38006 B14400.207;38129 B14400.169;43714 B14400.194;43728 B14400.170;44096 B14400.226;44144 B14400.173;44510 B14400.196;44565 B14400.174;44514 B14400.209;44569 B14400.177;44712 B14400.198;44758 B14400.178;44516 B14400.210;44571 B14400.181;44713 B14400.200;44759 B14400.182;44716 B14400.211;44762 B14400.185;44775 B14400.202;44793 B14400.186"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-515597) 67108864, degreeTerms% "12276 1;12279 -1;23192 -1;23476 -1;30851 -1;31278 -1;30857 -1;31284 -1;37999 -1;38124 -1;30860 -1;31287 -1;38000 -1;38125 -1;38006 -1;38129 -1;43714 -1;43728 -1;44096 -1;44144 -1;44510 -1;44565 -1;44514 -1;44569 -1;44712 -1;44758 -1;44516 -1;44571 -1;44713 -1;44759 -1;44716 -1;44762 -1;44775 -1;44793 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12276 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-780205) 33554432, degreeTerms% "12276 1;12278 -1;23198 -1;23481 -1;30855 -1;31282 -1;30860 -2;31287 -2;38000 -2;38125 -2;38006 -1;38129 -1;43714 -1;43728 -1;44105 -1;44147 -1;44513 -1;44568 -1;44516 -2;44571 -2;44713 -2;44759 -2;44716 -1;44762 -1;44775 -1;44793 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12278 B14400.142;23198 B14400.239;23481 B14400.163;30855 B14400.191;31282 B14400.164;30860 B14400.206;31287 B14400.165;38000 B14400.192;38125 B14400.166;30860 B14400.224;31287 B14400.167;38000 B14400.193;38125 B14400.168;38006 B14400.207;38129 B14400.169;43714 B14400.194;43728 B14400.170;44105 B14400.246;44147 B14400.179;44513 B14400.199;44568 B14400.180;44516 B14400.210;44571 B14400.181;44713 B14400.200;44759 B14400.182;44516 B14400.215;44571 B14400.183;44713 B14400.201;44759 B14400.184;44716 B14400.211;44762 B14400.185;44775 B14400.202;44793 B14400.186"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12276 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1570705) 67108864, degreeTerms% "12276 1;12277 -1;43656 -1;43811 -1;44090 -1;44143 -1;44096 -2;44144 -2;44510 -2;44565 -2;44514 -1;44569 -1;44712 -1;44758 -1;44105 -1;44147 -1;44513 -1;44568 -1;44516 -2;44571 -2;44713 -2;44759 -2;44716 -1;44762 -1;44775 -1;44793 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12277 B14400.142;43656 B14400.212;43811 B14400.171;44090 B14400.195;44143 B14400.172;44096 B14400.226;44144 B14400.173;44510 B14400.196;44565 B14400.174;44096 B14400.245;44144 B14400.175;44510 B14400.197;44565 B14400.176;44514 B14400.209;44569 B14400.177;44712 B14400.198;44758 B14400.178;44105 B14400.246;44147 B14400.179;44513 B14400.199;44568 B14400.180;44516 B14400.210;44571 B14400.181;44713 B14400.200;44759 B14400.182;44516 B14400.215;44571 B14400.183;44713 B14400.201;44759 B14400.184;44716 B14400.211;44762 B14400.185;44775 B14400.202;44793 B14400.186"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03780 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-576335) 67108864, degreeTerms% "03780 1;03781 -1;12285 -1;14464 -4;15736 -2;15764 -4;15908 -4;15937 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03781 B14400.125;12285 B14400.236;14464 B14400.146;14464 B14400.134;15736 B14400.135;14464 B14400.234;15764 B14400.147;15764 B14400.136;15908 B14400.137;14464 B14400.230;15764 B14400.148;15764 B14400.138;15908 B14400.139;15736 B14400.154;15908 B14400.248;15908 B14400.249;15937 B14400.242"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03780 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-154749) 33554432, degreeTerms% "03780 1;03783 -1;12258 -1;14464 -1;14416 -1;15736 -1;14444 -2;15764 -2;15724 -3;15908 -3;15903 -1;15937 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03783 B14400.250;12258 B14400.142;14416 B14400.127;14444 B14400.143;15724 B14400.129;14444 B14400.144;15724 B14400.131;15724 B14400.251;15903 B14400.243;14464 B14400.146;15736 B14400.135;15764 B14400.147;15908 B14400.137;15764 B14400.148;15908 B14400.139;15908 B14400.248;15937 B14400.242"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-154749) 33554432, degreeTerms% "03780 1;03783 -1;12258 -1;14464 -1;14416 -1;15736 -1;14444 -2;15764 -2;15724 -3;15908 -3;15903 -1;15937 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows14512
end
end

/- ENReplay.Batches.Degree.B0227 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows14528

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03780 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-154749) 33554432, degreeTerms% "03780 1;03783 -1;12258 -1;14464 -1;14444 -2;15764 -2;15724 -3;15908 -3;14416 -1;15736 -1;15903 -1;15937 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03783 B14400.250;12258 B14400.142;14416 B14400.127;14444 B14400.143;15724 B14400.129;14444 B14400.144;15724 B14400.131;15724 B14400.251;15903 B14400.243;14464 B14400.146;15736 B14400.135;15764 B14400.147;15908 B14400.137;15764 B14400.148;15908 B14400.139;15908 B14400.248;15937 B14400.242"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-154749) 33554432, degreeTerms% "03780 1;03783 -1;12258 -1;14464 -1;14444 -2;15764 -2;15724 -3;15908 -3;14416 -1;15736 -1;15903 -1;15937 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12282 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-24015) 4194304, degreeTerms% "12282 1;12285 -1;21620 -1;23477 -4;31280 -2;31285 -4;38126 -4;43729 -1;43812 -1;44145 -4;44566 -2;44570 -4;44760 -4;44794 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12285 B14400.142;21620 B14400.155;23477 B14400.156;23477 B14400.157;31280 B14400.158;23477 B14400.252;31285 B14400.160;31285 B14400.161;38126 B14400.162;23477 B14400.253;31285 B14400.164;31285 B14400.165;38126 B14400.166;31280 B14400.167;38126 B14400.254;38126 B14400.255;43729 B14400.170;43812 B14400.171;44145 B14400.172;44145 B14400.173;44566 B14400.174;44145 B14400.256;44570 B14400.176;44570 B14400.177;44760 B14400.178;44145 B14400.257;44570 B14400.180;44570 B14400.181;44760 B14400.182;44566 B14400.183;44760 B14400.258;44760 B14400.259;44794 B14400.186"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12282 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (143675) 67108864, degreeTerms% "12282 1;12284 -1;23193 -1;23477 -1;30853 -1;31280 -1;30858 -2;31285 -2;38002 -3;38126 -3;43716 -1;43729 -1;44097 -1;44145 -1;44511 -1;44566 -1;44515 -2;44570 -2;44714 -3;44760 -3;44776 -1;44794 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12284 B14400.260;23193 B14400.225;23477 B14400.156;30853 B14400.188;31280 B14400.158;30858 B14400.189;31285 B14400.160;38002 B14400.190;38126 B14400.162;30858 B14400.191;31285 B14400.164;38002 B14400.192;38126 B14400.166;38002 B14400.261;38126 B14400.254;43716 B14400.194;43729 B14400.170;44097 B14400.195;44145 B14400.172;44511 B14400.196;44566 B14400.174;44515 B14400.197;44570 B14400.176;44714 B14400.198;44760 B14400.178;44515 B14400.199;44570 B14400.180;44714 B14400.200;44760 B14400.182;44714 B14400.262;44760 B14400.258;44776 B14400.202;44794 B14400.186"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (143675) 67108864, degreeTerms% "12282 1;12284 -1;23193 -1;23477 -1;30853 -1;31280 -1;30858 -2;31285 -2;38002 -3;38126 -3;43716 -1;43729 -1;44097 -1;44145 -1;44511 -1;44566 -1;44515 -2;44570 -2;44714 -3;44760 -3;44776 -1;44794 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12282 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (143675) 67108864, degreeTerms% "12282 1;12284 -1;23193 -1;23477 -1;30858 -2;31285 -2;38002 -3;38126 -3;30853 -1;31280 -1;43716 -1;43729 -1;44097 -1;44145 -1;44515 -2;44570 -2;44714 -3;44760 -3;44511 -1;44566 -1;44776 -1;44794 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12284 B14400.260;23193 B14400.225;23477 B14400.156;30853 B14400.188;31280 B14400.158;30858 B14400.189;31285 B14400.160;38002 B14400.190;38126 B14400.162;30858 B14400.191;31285 B14400.164;38002 B14400.192;38126 B14400.166;38002 B14400.261;38126 B14400.254;43716 B14400.194;43729 B14400.170;44097 B14400.195;44145 B14400.172;44511 B14400.196;44566 B14400.174;44515 B14400.197;44570 B14400.176;44714 B14400.198;44760 B14400.178;44515 B14400.199;44570 B14400.180;44714 B14400.200;44760 B14400.182;44714 B14400.262;44760 B14400.258;44776 B14400.202;44794 B14400.186"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (143675) 67108864, degreeTerms% "12282 1;12284 -1;23193 -1;23477 -1;30858 -2;31285 -2;38002 -3;38126 -3;30853 -1;31280 -1;43716 -1;43729 -1;44097 -1;44145 -1;44515 -2;44570 -2;44714 -3;44760 -3;44511 -1;44566 -1;44776 -1;44794 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5887, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12282 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-515211) 67108864, degreeTerms% "12282 1;12283 -1;43657 -1;43812 -1;44097 -4;44145 -4;44511 -2;44566 -2;44515 -4;44570 -4;44714 -4;44760 -4;44776 -1;44794 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12283 B14400.142;43657 B14400.212;43812 B14400.171;44097 B14400.195;44145 B14400.172;44097 B14400.226;44145 B14400.173;44511 B14400.196;44566 B14400.174;44097 B14400.263;44145 B14400.256;44515 B14400.197;44570 B14400.176;44515 B14400.209;44570 B14400.177;44714 B14400.198;44760 B14400.178;44097 B14400.264;44145 B14400.257;44515 B14400.199;44570 B14400.180;44515 B14400.210;44570 B14400.181;44714 B14400.200;44760 B14400.182;44511 B14400.215;44566 B14400.183;44714 B14400.262;44760 B14400.258;44714 B14400.265;44760 B14400.259;44776 B14400.202;44794 B14400.186"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12286 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-15311) 262144, degreeTerms% "12286 1;12291 -1;21685 -1;23501 -1;25142 -1;32082 -1;25155 -2;32155 -2;32121 -2;38146 -2;34778 -1;38446 -1;43749 -1;43863 -1;23512 -1;43743 -1;32106 -1;43770 -1;32182 -2;43857 -2;38170 -2;43917 -2;38470 -1;44848 -1;43890 -1;44883 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12291 B14400.266;21685 B14400.267;23501 B14400.268;25142 B14400.269;32082 B14400.270;25155 B14400.271;32155 B14400.272;32121 B14400.273;38146 B14400.274;25155 B14400.275;32155 B14400.276;32121 B14400.277;38146 B14400.278;34778 B14400.279;38446 B14400.280;43749 B14400.281;43863 B14400.282;23512 B14400.283;43743 B14400.284;32106 B14400.285;43770 B14400.286;32182 B14400.287;43857 B14400.288;38170 B14400.289;43917 B14400.290;32182 B14400.291;43857 B14400.292;38170 B14400.293;43917 B14400.294;38470 B14400.295;44848 B14400.296;43890 B14400.297;44883 B14400.298"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12286 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-833899) 67108864, degreeTerms% "12286 1;12290 -1;22050 -1;23501 -1;25177 -1;32082 -1;28256 -2;32155 -2;32200 -2;38146 -2;38233 -1;38446 -1;43834 -1;43863 -1;32038 -1;43743 -1;34793 -1;43770 -1;38252 -2;43857 -2;38492 -2;43917 -2;44813 -1;44848 -1;44861 -1;44883 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12290 B14400.266;22050 B14400.299;23501 B14400.268;25177 B14400.300;32082 B14400.270;28256 B14400.301;32155 B14400.272;32200 B14400.302;38146 B14400.274;28256 B14400.303;32155 B14400.276;32200 B14400.304;38146 B14400.278;38233 B14400.305;38446 B14400.280;43834 B14400.306;43863 B14400.282;32038 B14400.307;43743 B14400.284;34793 B14400.308;43770 B14400.286;38252 B14400.309;43857 B14400.288;38492 B14400.310;43917 B14400.290;38252 B14400.311;43857 B14400.292;38492 B14400.312;43917 B14400.294;44813 B14400.313;44848 B14400.296;44861 B14400.314;44883 B14400.298"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12286 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2151701) 67108864, degreeTerms% "12286 1;12289 -1;21704 -1;25142 -1;25177 -1;32082 -1;23522 -2;32121 -2;32200 -2;38146 -2;43730 -1;43749 -1;43834 -1;43863 -1;25191 -1;32106 -1;34793 -1;43770 -1;32209 -2;38170 -2;38492 -2;43917 -2;43848 -1;43890 -1;44861 -1;44883 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12289 B14400.266;21704 B14400.315;25142 B14400.269;25177 B14400.300;32082 B14400.270;23522 B14400.316;32121 B14400.273;32200 B14400.302;38146 B14400.274;23522 B14400.317;32121 B14400.277;32200 B14400.304;38146 B14400.278;43730 B14400.318;43749 B14400.281;43834 B14400.306;43863 B14400.282;25191 B14400.319;32106 B14400.285;34793 B14400.308;43770 B14400.286;32209 B14400.320;38170 B14400.289;38492 B14400.310;43917 B14400.290;32209 B14400.321;38170 B14400.293;38492 B14400.312;43917 B14400.294;43848 B14400.322;43890 B14400.297;44861 B14400.314;44883 B14400.298"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12286 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-490447) 16777216, degreeTerms% "12286 1;12288 -1;22075 -1;25155 -1;28256 -1;32155 -1;23522 -1;32121 -1;32200 -1;38146 -1;32050 -1;34778 -1;38233 -1;38446 -1;43730 -1;43749 -1;43834 -1;43863 -1;28279 -1;32182 -1;38252 -1;43857 -1;32209 -1;38170 -1;38492 -1;43917 -1;38245 -1;38470 -1;44813 -1;44848 -1;43848 -1;43890 -1;44861 -1;44883 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12288 B14400.323;22075 B14400.324;25155 B14400.271;28256 B14400.301;32155 B14400.272;23522 B14400.316;32121 B14400.273;32200 B14400.302;38146 B14400.274;32050 B14400.325;34778 B14400.279;38233 B14400.305;38446 B14400.280;43730 B14400.318;43749 B14400.281;43834 B14400.306;43863 B14400.282;28279 B14400.326;32182 B14400.287;38252 B14400.309;43857 B14400.288;32209 B14400.320;38170 B14400.289;38492 B14400.310;43917 B14400.290;38245 B14400.327;38470 B14400.295;44813 B14400.313;44848 B14400.296;43848 B14400.322;43890 B14400.297;44861 B14400.314;44883 B14400.298"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-490447) 16777216, degreeTerms% "12286 1;12288 -1;22075 -1;25155 -1;28256 -1;32155 -1;23522 -1;32121 -1;32200 -1;38146 -1;32050 -1;34778 -1;38233 -1;38446 -1;43730 -1;43749 -1;43834 -1;43863 -1;28279 -1;32182 -1;38252 -1;43857 -1;32209 -1;38170 -1;38492 -1;43917 -1;38245 -1;38470 -1;44813 -1;44848 -1;43848 -1;43890 -1;44861 -1;44883 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12286 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-293827) 8388608, degreeTerms% "12286 1;12287 -1;22072 -1;23512 -1;32038 -1;43743 -1;25191 -1;32106 -1;34793 -1;43770 -1;28279 -2;32182 -2;38252 -2;43857 -2;32209 -2;38170 -2;38492 -2;43917 -2;38245 -1;38470 -1;44813 -1;44848 -1;43848 -1;43890 -1;44861 -1;44883 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12287 B14400.266;22072 B14400.328;23512 B14400.283;32038 B14400.307;43743 B14400.284;25191 B14400.319;32106 B14400.285;34793 B14400.308;43770 B14400.286;28279 B14400.326;32182 B14400.287;38252 B14400.309;43857 B14400.288;32209 B14400.320;38170 B14400.289;38492 B14400.310;43917 B14400.290;28279 B14400.329;32182 B14400.291;38252 B14400.311;43857 B14400.292;32209 B14400.321;38170 B14400.293;38492 B14400.312;43917 B14400.294;38245 B14400.327;38470 B14400.295;44813 B14400.313;44848 B14400.296;43848 B14400.322;43890 B14400.297;44861 B14400.314;44883 B14400.298"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12292 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-270477) 8388608, degreeTerms% "12292 1;12297 -1;21686 -1;23502 -1;25139 -1;32083 -1;25156 -2;32156 -2;32096 -2;38147 -2;34780 -1;38448 -1;43750 -1;43865 -1;23508 -1;43738 -1;32093 -1;43760 -1;32167 -2;43846 -2;38159 -2;43888 -2;38464 -1;44849 -1;43883 -1;44884 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12297 B14400.266;21686 B14400.267;23502 B14400.268;25139 B14400.269;32083 B14400.270;25156 B14400.271;32156 B14400.272;32096 B14400.273;38147 B14400.274;25156 B14400.275;32156 B14400.276;32096 B14400.277;38147 B14400.278;34780 B14400.279;38448 B14400.280;43750 B14400.281;43865 B14400.282;23508 B14400.283;43738 B14400.284;32093 B14400.285;43760 B14400.286;32167 B14400.287;43846 B14400.330;38159 B14400.289;43888 B14400.290;32167 B14400.291;43846 B14400.331;38159 B14400.293;43888 B14400.294;38464 B14400.295;44849 B14400.296;43883 B14400.297;44884 B14400.298"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12292 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (530921) 67108864, degreeTerms% "12292 1;12296 -1;22053 -1;23502 -1;25166 -1;32083 -1;28262 -2;32156 -2;32170 -2;38147 -2;38234 -1;38448 -1;43835 -1;43865 -1;32043 -1;43738 -1;34787 -1;43760 -1;38244 -2;43846 -2;38469 -2;43888 -2;44814 -1;44849 -1;44856 -1;44884 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12296 B14400.266;22053 B14400.299;23502 B14400.268;25166 B14400.300;32083 B14400.270;28262 B14400.301;32156 B14400.272;32170 B14400.302;38147 B14400.274;28262 B14400.303;32156 B14400.276;32170 B14400.304;38147 B14400.278;38234 B14400.305;38448 B14400.280;43835 B14400.306;43865 B14400.282;32043 B14400.307;43738 B14400.284;34787 B14400.308;43760 B14400.286;38244 B14400.332;43846 B14400.330;38469 B14400.310;43888 B14400.290;38244 B14400.333;43846 B14400.331;38469 B14400.312;43888 B14400.294;44814 B14400.313;44849 B14400.296;44856 B14400.314;44884 B14400.298"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14528
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14544

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12292 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3191251) 67108864, degreeTerms% "12292 1;12295 -1;21695 -1;25139 -1;25166 -1;32083 -1;23510 -2;32096 -2;32170 -2;38147 -2;43731 -1;43750 -1;43835 -1;43865 -1;25170 -1;32093 -1;34787 -1;43760 -1;32173 -2;38159 -2;38469 -2;43888 -2;43841 -1;43883 -1;44856 -1;44884 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12295 B14400.266;21695 B14400.315;25139 B14400.269;25166 B14400.300;32083 B14400.270;23510 B14400.316;32096 B14400.273;32170 B14400.302;38147 B14400.274;23510 B14400.317;32096 B14400.277;32170 B14400.304;38147 B14400.278;43731 B14400.318;43750 B14400.281;43835 B14400.306;43865 B14400.282;25170 B14400.319;32093 B14400.285;34787 B14400.308;43760 B14400.286;32173 B14400.320;38159 B14400.289;38469 B14400.310;43888 B14400.290;32173 B14400.321;38159 B14400.293;38469 B14400.312;43888 B14400.294;43841 B14400.322;43883 B14400.297;44856 B14400.314;44884 B14400.298"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12292 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1454561) 67108864, degreeTerms% "12292 1;12294 -1;22070 -1;25156 -1;28262 -1;32156 -1;23510 -1;32096 -1;32170 -1;38147 -1;32052 -1;34780 -1;38234 -1;38448 -1;43731 -1;43750 -1;43835 -1;43865 -1;28278 -1;32167 -1;38244 -1;43846 -1;32173 -1;38159 -1;38469 -1;43888 -1;38239 -1;38464 -1;44814 -1;44849 -1;43841 -1;43883 -1;44856 -1;44884 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12294 B14400.323;22070 B14400.324;25156 B14400.271;28262 B14400.301;32156 B14400.272;23510 B14400.316;32096 B14400.273;32170 B14400.302;38147 B14400.274;32052 B14400.325;34780 B14400.279;38234 B14400.305;38448 B14400.280;43731 B14400.318;43750 B14400.281;43835 B14400.306;43865 B14400.282;28278 B14400.326;32167 B14400.287;38244 B14400.332;43846 B14400.330;32173 B14400.320;38159 B14400.289;38469 B14400.310;43888 B14400.290;38239 B14400.327;38464 B14400.295;44814 B14400.313;44849 B14400.296;43841 B14400.322;43883 B14400.297;44856 B14400.314;44884 B14400.298"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1454561) 67108864, degreeTerms% "12292 1;12294 -1;22070 -1;25156 -1;28262 -1;32156 -1;23510 -1;32096 -1;32170 -1;38147 -1;32052 -1;34780 -1;38234 -1;38448 -1;43731 -1;43750 -1;43835 -1;43865 -1;28278 -1;32167 -1;38244 -1;43846 -1;32173 -1;38159 -1;38469 -1;43888 -1;38239 -1;38464 -1;44814 -1;44849 -1;43841 -1;43883 -1;44856 -1;44884 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12292 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2198903) 67108864, degreeTerms% "12292 1;12293 -1;22069 -1;23508 -1;32043 -1;43738 -1;25170 -1;32093 -1;34787 -1;43760 -1;28278 -2;32167 -2;38244 -2;43846 -2;32173 -2;38159 -2;38469 -2;43888 -2;38239 -1;38464 -1;44814 -1;44849 -1;43841 -1;43883 -1;44856 -1;44884 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12293 B14400.266;22069 B14400.328;23508 B14400.283;32043 B14400.307;43738 B14400.284;25170 B14400.319;32093 B14400.285;34787 B14400.308;43760 B14400.286;28278 B14400.326;32167 B14400.287;38244 B14400.332;43846 B14400.330;32173 B14400.320;38159 B14400.289;38469 B14400.310;43888 B14400.290;28278 B14400.329;32167 B14400.291;38244 B14400.333;43846 B14400.331;32173 B14400.321;38159 B14400.293;38469 B14400.312;43888 B14400.294;38239 B14400.327;38464 B14400.295;44814 B14400.313;44849 B14400.296;43841 B14400.322;43883 B14400.297;44856 B14400.314;44884 B14400.298"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12298 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-490171) 8388608, degreeTerms% "12298 1;12302 -1;21687 -1;23503 -2;25143 -1;32085 -2;25157 -2;32158 -4;32122 -2;38149 -4;34779 -1;38449 -2;43751 -1;43866 -2;43744 -1;43771 -1;43858 -2;43918 -2;44850 -1;44885 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12302 B14400.266;21687 B14400.267;23503 B14400.268;25143 B14400.269;32085 B14400.270;25157 B14400.271;32158 B14400.272;32122 B14400.273;38149 B14400.274;25157 B14400.275;32158 B14400.276;32122 B14400.277;38149 B14400.278;34779 B14400.279;38449 B14400.280;43751 B14400.281;43866 B14400.282;23503 B14400.283;43744 B14400.284;32085 B14400.285;43771 B14400.286;32158 B14400.287;43858 B14400.288;38149 B14400.289;43918 B14400.290;32158 B14400.291;43858 B14400.292;38149 B14400.293;43918 B14400.294;38449 B14400.295;44850 B14400.296;43866 B14400.297;44885 B14400.298"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12298 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (56807) 67108864, degreeTerms% "12298 1;12299 -1;22054 -1;23503 -1;25181 -1;32085 -1;28263 -2;32158 -2;32203 -2;38149 -2;38235 -1;38449 -1;43836 -1;43866 -1;32040 -1;43744 -1;34795 -1;43771 -1;38254 -2;43858 -2;38493 -2;43918 -2;44815 -1;44850 -1;44862 -1;44885 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12299 B14400.334;22054 B14400.299;23503 B14400.268;25181 B14400.300;32085 B14400.270;28263 B14400.301;32158 B14400.272;32203 B14400.302;38149 B14400.274;28263 B14400.303;32158 B14400.276;32203 B14400.304;38149 B14400.278;38235 B14400.305;38449 B14400.280;43836 B14400.306;43866 B14400.282;32040 B14400.307;43744 B14400.284;34795 B14400.308;43771 B14400.286;38254 B14400.309;43858 B14400.288;38493 B14400.310;43918 B14400.290;38254 B14400.311;43858 B14400.292;38493 B14400.312;43918 B14400.294;44815 B14400.313;44850 B14400.296;44862 B14400.314;44885 B14400.298"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12298 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3620125) 67108864, degreeTerms% "12298 1;12301 -1;21705 -1;25143 -1;25181 -2;32085 -2;23523 -2;32122 -2;32203 -4;38149 -4;43732 -1;43751 -1;43836 -2;43866 -2;34795 -1;43771 -1;38493 -2;43918 -2;44862 -1;44885 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12301 B14400.266;21705 B14400.315;25143 B14400.269;25181 B14400.300;32085 B14400.270;23523 B14400.316;32122 B14400.273;32203 B14400.302;38149 B14400.274;23523 B14400.317;32122 B14400.277;32203 B14400.304;38149 B14400.278;43732 B14400.318;43751 B14400.281;43836 B14400.306;43866 B14400.282;25181 B14400.319;32085 B14400.285;34795 B14400.308;43771 B14400.286;32203 B14400.320;38149 B14400.289;38493 B14400.310;43918 B14400.290;32203 B14400.321;38149 B14400.293;38493 B14400.312;43918 B14400.294;43836 B14400.322;43866 B14400.297;44862 B14400.314;44885 B14400.298"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12298 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (31301) 16777216, degreeTerms% "12298 1;12300 -1;22076 -1;25157 -1;28263 -2;32158 -2;23523 -1;32122 -1;32203 -2;38149 -2;32051 -1;34779 -1;38235 -2;38449 -2;43732 -1;43751 -1;43836 -2;43866 -2;38254 -1;43858 -1;38493 -1;43918 -1;44815 -1;44850 -1;44862 -1;44885 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12300 B14400.323;22076 B14400.324;25157 B14400.271;28263 B14400.301;32158 B14400.272;23523 B14400.316;32122 B14400.273;32203 B14400.302;38149 B14400.274;32051 B14400.325;34779 B14400.279;38235 B14400.305;38449 B14400.280;43732 B14400.318;43751 B14400.281;43836 B14400.306;43866 B14400.282;28263 B14400.326;32158 B14400.287;38254 B14400.309;43858 B14400.288;32203 B14400.320;38149 B14400.289;38493 B14400.310;43918 B14400.290;38235 B14400.327;38449 B14400.295;44815 B14400.313;44850 B14400.296;43836 B14400.322;43866 B14400.297;44862 B14400.314;44885 B14400.298"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (31301) 16777216, degreeTerms% "12298 1;12300 -1;22076 -1;25157 -1;28263 -2;32158 -2;23523 -1;32122 -1;32203 -2;38149 -2;32051 -1;34779 -1;38235 -2;38449 -2;43732 -1;43751 -1;43836 -2;43866 -2;38254 -1;43858 -1;38493 -1;43918 -1;44815 -1;44850 -1;44862 -1;44885 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12298 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (56807) 67108864, degreeTerms% "12298 1;12299 -1;22054 -1;23503 -1;32040 -1;43744 -1;25181 -1;32085 -1;34795 -1;43771 -1;28263 -2;32158 -2;38254 -2;43858 -2;32203 -2;38149 -2;38493 -2;43918 -2;38235 -1;38449 -1;44815 -1;44850 -1;43836 -1;43866 -1;44862 -1;44885 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12299 B14400.334;22054 B14400.299;23503 B14400.268;25181 B14400.300;32085 B14400.270;28263 B14400.301;32158 B14400.272;32203 B14400.302;38149 B14400.274;28263 B14400.303;32158 B14400.276;32203 B14400.304;38149 B14400.278;38235 B14400.305;38449 B14400.280;43836 B14400.306;43866 B14400.282;32040 B14400.307;43744 B14400.284;34795 B14400.308;43771 B14400.286;38254 B14400.309;43858 B14400.288;38493 B14400.310;43918 B14400.290;38254 B14400.311;43858 B14400.292;38493 B14400.312;43918 B14400.294;44815 B14400.313;44850 B14400.296;44862 B14400.314;44885 B14400.298"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12303 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1186821) 67108864, degreeTerms% "12303 1;12308 -1;21689 -1;23504 -1;25147 -1;32087 -1;25162 -2;32160 -2;32124 -2;38151 -2;34783 -1;38451 -1;43752 -1;43868 -1;23514 -1;43745 -1;32108 -1;43774 -1;32184 -2;43861 -2;38172 -2;43919 -2;38472 -1;44851 -1;43892 -1;44886 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12308 B14400.266;21689 B14400.267;23504 B14400.268;25147 B14400.269;32087 B14400.270;25162 B14400.271;32160 B14400.272;32124 B14400.273;38151 B14400.274;25162 B14400.275;32160 B14400.276;32124 B14400.277;38151 B14400.278;34783 B14400.279;38451 B14400.280;43752 B14400.281;43868 B14400.282;23514 B14400.283;43745 B14400.284;32108 B14400.285;43774 B14400.286;32184 B14400.287;43861 B14400.288;38172 B14400.289;43919 B14400.290;32184 B14400.291;43861 B14400.292;38172 B14400.293;43919 B14400.294;38472 B14400.295;44851 B14400.296;43892 B14400.297;44886 B14400.298"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12303 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (469423) 33554432, degreeTerms% "12303 1;12307 -1;22051 -1;23504 -1;25178 -1;32087 -1;28257 -2;32160 -2;32201 -2;38151 -2;38235 -1;38451 -1;43836 -1;43868 -1;32033 -1;43745 -1;34791 -1;43774 -1;38251 -2;43861 -2;38487 -2;43919 -2;44816 -1;44851 -1;44863 -1;44886 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12307 B14400.266;22051 B14400.299;23504 B14400.268;25178 B14400.300;32087 B14400.270;28257 B14400.301;32160 B14400.272;32201 B14400.302;38151 B14400.274;28257 B14400.303;32160 B14400.276;32201 B14400.304;38151 B14400.278;38235 B14400.335;38451 B14400.280;43836 B14400.336;43868 B14400.282;32033 B14400.307;43745 B14400.284;34791 B14400.308;43774 B14400.286;38251 B14400.309;43861 B14400.288;38487 B14400.310;43919 B14400.290;38251 B14400.311;43861 B14400.292;38487 B14400.312;43919 B14400.294;44816 B14400.313;44851 B14400.296;44863 B14400.314;44886 B14400.298"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12303 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-674433) 67108864, degreeTerms% "12303 1;12306 -1;21706 -1;25147 -1;25178 -1;32087 -1;23524 -2;32124 -2;32201 -2;38151 -2;43733 -1;43752 -1;43836 -1;43868 -1;25185 -1;32108 -1;34791 -1;43774 -1;32206 -2;38172 -2;38487 -2;43919 -2;43849 -1;43892 -1;44863 -1;44886 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12306 B14400.266;21706 B14400.315;25147 B14400.269;25178 B14400.300;32087 B14400.270;23524 B14400.316;32124 B14400.273;32201 B14400.302;38151 B14400.274;23524 B14400.317;32124 B14400.277;32201 B14400.304;38151 B14400.278;43733 B14400.318;43752 B14400.281;43836 B14400.336;43868 B14400.282;25185 B14400.319;32108 B14400.285;34791 B14400.308;43774 B14400.286;32206 B14400.320;38172 B14400.289;38487 B14400.310;43919 B14400.290;32206 B14400.321;38172 B14400.293;38487 B14400.312;43919 B14400.294;43849 B14400.322;43892 B14400.297;44863 B14400.314;44886 B14400.298"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12303 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (248095) 67108864, degreeTerms% "12303 1;12305 -1;22077 -1;25162 -1;28257 -1;32160 -1;23524 -1;32124 -1;32201 -1;38151 -1;32053 -1;34783 -1;38235 -1;38451 -1;43733 -1;43752 -1;43836 -1;43868 -1;28270 -1;32184 -1;38251 -1;43861 -1;32206 -1;38172 -1;38487 -1;43919 -1;38246 -1;38472 -1;44816 -1;44851 -1;43849 -1;43892 -1;44863 -1;44886 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12305 B14400.323;22077 B14400.324;25162 B14400.271;28257 B14400.301;32160 B14400.272;23524 B14400.316;32124 B14400.273;32201 B14400.302;38151 B14400.274;32053 B14400.325;34783 B14400.279;38235 B14400.335;38451 B14400.280;43733 B14400.318;43752 B14400.281;43836 B14400.336;43868 B14400.282;28270 B14400.326;32184 B14400.287;38251 B14400.309;43861 B14400.288;32206 B14400.320;38172 B14400.289;38487 B14400.310;43919 B14400.290;38246 B14400.327;38472 B14400.295;44816 B14400.313;44851 B14400.296;43849 B14400.322;43892 B14400.297;44863 B14400.314;44886 B14400.298"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (248095) 67108864, degreeTerms% "12303 1;12305 -1;22077 -1;25162 -1;28257 -1;32160 -1;23524 -1;32124 -1;32201 -1;38151 -1;32053 -1;34783 -1;38235 -1;38451 -1;43733 -1;43752 -1;43836 -1;43868 -1;28270 -1;32184 -1;38251 -1;43861 -1;32206 -1;38172 -1;38487 -1;43919 -1;38246 -1;38472 -1;44816 -1;44851 -1;43849 -1;43892 -1;44863 -1;44886 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12303 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-74939) 8388608, degreeTerms% "12303 1;12304 -1;22060 -1;23514 -1;32033 -1;43745 -1;25185 -1;32108 -1;34791 -1;43774 -1;28270 -2;32184 -2;38251 -2;43861 -2;32206 -2;38172 -2;38487 -2;43919 -2;38246 -1;38472 -1;44816 -1;44851 -1;43849 -1;43892 -1;44863 -1;44886 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12304 B14400.266;22060 B14400.328;23514 B14400.283;32033 B14400.307;43745 B14400.284;25185 B14400.319;32108 B14400.285;34791 B14400.308;43774 B14400.286;28270 B14400.326;32184 B14400.287;38251 B14400.309;43861 B14400.288;32206 B14400.320;38172 B14400.289;38487 B14400.310;43919 B14400.290;28270 B14400.329;32184 B14400.291;38251 B14400.311;43861 B14400.292;32206 B14400.321;38172 B14400.293;38487 B14400.312;43919 B14400.294;38246 B14400.327;38472 B14400.295;44816 B14400.313;44851 B14400.296;43849 B14400.322;43892 B14400.297;44863 B14400.314;44886 B14400.298"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14544
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14560

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12309 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2212915) 67108864, degreeTerms% "12309 1;12312 -1;21690 -1;23505 -1;25145 -1;32088 -2;25159 -1;32161 -1;38152 -1;25163 -1;32164 -1;32109 -2;38154 -2;34782 -1;38454 -1;43754 -2;43871 -2;23516 -1;43734 -1;32185 -1;43838 -1;32188 -1;43852 -1;38173 -1;43895 -2;38475 -1;44852 -1;44887 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12312 B14400.337;21690 B14400.267;23505 B14400.268;25145 B14400.269;32088 B14400.270;25159 B14400.271;32161 B14400.272;32088 B14400.273;38152 B14400.274;25163 B14400.275;32164 B14400.276;32109 B14400.277;38154 B14400.278;34782 B14400.279;38454 B14400.280;43754 B14400.281;43871 B14400.282;23516 B14400.283;43734 B14400.284;32109 B14400.285;43754 B14400.286;32185 B14400.287;43838 B14400.288;38154 B14400.338;43871 B14400.290;32188 B14400.291;43852 B14400.331;38173 B14400.339;43895 B14400.294;38475 B14400.295;44852 B14400.296;43895 B14400.297;44887 B14400.298"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12309 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-653515) 67108864, degreeTerms% "12309 1;12311 -1;22055 -1;23505 -1;25159 -1;32088 -1;28259 -1;32161 -2;38152 -1;28264 -1;32164 -1;32185 -1;38154 -1;38237 -2;38454 -2;43838 -2;43871 -2;32042 -1;43734 -1;34782 -1;43754 -1;38249 -1;43852 -1;38475 -1;43895 -1;44817 -1;44852 -2;44887 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12311 B14400.337;22055 B14400.299;23505 B14400.268;25159 B14400.300;32088 B14400.270;28259 B14400.301;32161 B14400.272;32161 B14400.302;38152 B14400.274;28264 B14400.303;32164 B14400.276;32185 B14400.304;38154 B14400.278;38237 B14400.335;38454 B14400.280;43838 B14400.336;43871 B14400.282;32042 B14400.307;43734 B14400.284;34782 B14400.308;43754 B14400.286;38237 B14400.309;43838 B14400.288;38454 B14400.310;43871 B14400.290;38249 B14400.333;43852 B14400.331;38475 B14400.312;43895 B14400.294;44817 B14400.313;44852 B14400.296;44852 B14400.314;44887 B14400.298"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12309 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2212915) 67108864, degreeTerms% "12309 1;12312 -1;21690 -1;25145 -1;25159 -1;32088 -2;23505 -1;32161 -1;38152 -1;23516 -1;32109 -2;32185 -1;38154 -2;43734 -1;43754 -2;43838 -1;43871 -2;25163 -1;34782 -1;32164 -1;38454 -1;32188 -1;38173 -1;38475 -1;43895 -2;43852 -1;44852 -1;44887 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12312 B14400.337;21690 B14400.267;23505 B14400.268;25145 B14400.269;32088 B14400.270;25159 B14400.271;32161 B14400.272;32088 B14400.273;38152 B14400.274;25163 B14400.275;32164 B14400.276;32109 B14400.277;38154 B14400.278;34782 B14400.279;38454 B14400.280;43754 B14400.281;43871 B14400.282;23516 B14400.283;43734 B14400.284;32109 B14400.285;43754 B14400.286;32185 B14400.287;43838 B14400.288;38154 B14400.338;43871 B14400.290;32188 B14400.291;43852 B14400.331;38173 B14400.339;43895 B14400.294;38475 B14400.295;44852 B14400.296;43895 B14400.297;44887 B14400.298"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12309 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-653515) 67108864, degreeTerms% "12309 1;12311 -1;22055 -1;25159 -1;28259 -1;32161 -2;23505 -1;32088 -1;38152 -1;32042 -1;34782 -1;38237 -2;38454 -2;43734 -1;43754 -1;43838 -2;43871 -2;28264 -1;32185 -1;32164 -1;38154 -1;38249 -1;38475 -1;44817 -1;44852 -2;43852 -1;43895 -1;44887 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12311 B14400.337;22055 B14400.299;23505 B14400.268;25159 B14400.300;32088 B14400.270;28259 B14400.301;32161 B14400.272;32161 B14400.302;38152 B14400.274;28264 B14400.303;32164 B14400.276;32185 B14400.304;38154 B14400.278;38237 B14400.335;38454 B14400.280;43838 B14400.336;43871 B14400.282;32042 B14400.307;43734 B14400.284;34782 B14400.308;43754 B14400.286;38237 B14400.309;43838 B14400.288;38454 B14400.310;43871 B14400.290;38249 B14400.333;43852 B14400.331;38475 B14400.312;43895 B14400.294;44817 B14400.313;44852 B14400.296;44852 B14400.314;44887 B14400.298"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12309 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-5849) 524288, degreeTerms% "12309 1;12310 -1;22073 -1;25163 -1;28264 -1;32164 -1;23516 -1;32109 -1;32185 -1;38154 -1;32042 -1;34782 -1;38237 -1;38454 -1;43734 -1;43754 -1;43838 -1;43871 -1;28280 -1;32188 -2;38249 -2;43852 -2;38173 -1;38475 -2;43895 -2;44817 -1;44852 -2;44887 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12310 B14400.337;22073 B14400.340;25163 B14400.275;28264 B14400.303;32164 B14400.276;23516 B14400.317;32109 B14400.277;32185 B14400.304;38154 B14400.278;32042 B14400.325;34782 B14400.279;38237 B14400.335;38454 B14400.280;43734 B14400.318;43754 B14400.281;43838 B14400.336;43871 B14400.282;28280 B14400.341;32188 B14400.291;38249 B14400.333;43852 B14400.331;32188 B14400.321;38173 B14400.339;38475 B14400.312;43895 B14400.294;38249 B14400.327;38475 B14400.295;44817 B14400.313;44852 B14400.296;43852 B14400.322;43895 B14400.297;44852 B14400.314;44887 B14400.298"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12309 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-5849) 524288, degreeTerms% "12309 1;12310 -1;22073 -1;23516 -1;32042 -1;43734 -1;25163 -1;32109 -1;34782 -1;43754 -1;28264 -1;32185 -1;38237 -1;43838 -1;32164 -1;38154 -1;38454 -1;43871 -1;28280 -1;32188 -2;38249 -2;43852 -2;38173 -1;38475 -2;43895 -2;44817 -1;44852 -2;44887 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12310 B14400.337;22073 B14400.340;25163 B14400.275;28264 B14400.303;32164 B14400.276;23516 B14400.317;32109 B14400.277;32185 B14400.304;38154 B14400.278;32042 B14400.325;34782 B14400.279;38237 B14400.335;38454 B14400.280;43734 B14400.318;43754 B14400.281;43838 B14400.336;43871 B14400.282;28280 B14400.341;32188 B14400.291;38249 B14400.333;43852 B14400.331;32188 B14400.321;38173 B14400.339;38475 B14400.312;43895 B14400.294;38249 B14400.327;38475 B14400.295;44817 B14400.313;44852 B14400.296;43852 B14400.322;43895 B14400.297;44852 B14400.314;44887 B14400.298"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12313 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-213681) 16777216, degreeTerms% "12313 1;12318 -1;21691 -1;23506 -1;25148 -1;32090 -1;25160 -2;32162 -2;32118 -2;38156 -2;34781 -1;38452 -1;43755 -1;43872 -1;23517 -1;43741 -1;32111 -1;43765 -1;32186 -2;43851 -2;38175 -2;43906 -2;38473 -1;44853 -1;43896 -1;44888 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12318 B14400.266;21691 B14400.267;23506 B14400.268;25148 B14400.269;32090 B14400.270;25160 B14400.271;32162 B14400.272;32118 B14400.273;38156 B14400.274;25160 B14400.275;32162 B14400.276;32118 B14400.277;38156 B14400.278;34781 B14400.279;38452 B14400.280;43755 B14400.281;43872 B14400.282;23517 B14400.283;43741 B14400.284;32111 B14400.285;43765 B14400.286;32186 B14400.287;43851 B14400.288;38175 B14400.289;43906 B14400.290;32186 B14400.291;43851 B14400.292;38175 B14400.293;43906 B14400.294;38473 B14400.295;44853 B14400.296;43896 B14400.297;44888 B14400.298"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12313 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (115569) 67108864, degreeTerms% "12313 1;12317 -1;22056 -1;23506 -1;25180 -1;32090 -1;28260 -2;32162 -2;32196 -2;38156 -2;38236 -1;38452 -1;43839 -1;43872 -1;32044 -1;43741 -1;34797 -1;43765 -1;38248 -2;43851 -2;38484 -2;43906 -2;44818 -1;44853 -1;44859 -1;44888 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12317 B14400.266;22056 B14400.299;23506 B14400.268;25180 B14400.300;32090 B14400.270;28260 B14400.301;32162 B14400.272;32196 B14400.302;38156 B14400.274;28260 B14400.303;32162 B14400.276;32196 B14400.304;38156 B14400.278;38236 B14400.305;38452 B14400.280;43839 B14400.306;43872 B14400.282;32044 B14400.307;43741 B14400.284;34797 B14400.308;43765 B14400.286;38248 B14400.309;43851 B14400.288;38484 B14400.310;43906 B14400.290;38248 B14400.311;43851 B14400.292;38484 B14400.312;43906 B14400.294;44818 B14400.313;44853 B14400.296;44859 B14400.314;44888 B14400.298"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12313 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (168857) 67108864, degreeTerms% "12313 1;12316 -1;21702 -1;25148 -1;25180 -1;32090 -1;23520 -2;32118 -2;32196 -2;38156 -2;43735 -1;43755 -1;43839 -1;43872 -1;25190 -1;32111 -1;34797 -1;43765 -1;32199 -2;38175 -2;38484 -2;43906 -2;43853 -1;43896 -1;44859 -1;44888 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12316 B14400.266;21702 B14400.315;25148 B14400.269;25180 B14400.300;32090 B14400.270;23520 B14400.316;32118 B14400.273;32196 B14400.302;38156 B14400.274;23520 B14400.317;32118 B14400.277;32196 B14400.304;38156 B14400.278;43735 B14400.318;43755 B14400.281;43839 B14400.306;43872 B14400.282;25190 B14400.319;32111 B14400.285;34797 B14400.308;43765 B14400.286;32199 B14400.320;38175 B14400.289;38484 B14400.310;43906 B14400.290;32199 B14400.321;38175 B14400.293;38484 B14400.312;43906 B14400.294;43853 B14400.322;43896 B14400.297;44859 B14400.314;44888 B14400.298"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12313 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-23591) 2097152, degreeTerms% "12313 1;12315 -1;22061 -1;25160 -1;28260 -1;32162 -1;23520 -1;32118 -1;32196 -1;38156 -1;32035 -1;34781 -1;38236 -1;38452 -1;43735 -1;43755 -1;43839 -1;43872 -1;28271 -1;32186 -1;38248 -1;43851 -1;32199 -1;38175 -1;38484 -1;43906 -1;38247 -1;38473 -1;44818 -1;44853 -1;43853 -1;43896 -1;44859 -1;44888 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12315 B14400.323;22061 B14400.324;25160 B14400.271;28260 B14400.301;32162 B14400.272;23520 B14400.316;32118 B14400.273;32196 B14400.302;38156 B14400.274;32035 B14400.325;34781 B14400.279;38236 B14400.305;38452 B14400.280;43735 B14400.318;43755 B14400.281;43839 B14400.306;43872 B14400.282;28271 B14400.342;32186 B14400.287;38248 B14400.309;43851 B14400.288;32199 B14400.320;38175 B14400.289;38484 B14400.310;43906 B14400.290;38247 B14400.327;38473 B14400.295;44818 B14400.313;44853 B14400.296;43853 B14400.322;43896 B14400.297;44859 B14400.314;44888 B14400.298"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.exactTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-23591) 2097152, degreeTerms% "12313 1;12315 -1;22061 -1;25160 -1;28260 -1;32162 -1;23520 -1;32118 -1;32196 -1;38156 -1;32035 -1;34781 -1;38236 -1;38452 -1;43735 -1;43755 -1;43839 -1;43872 -1;28271 -1;32186 -1;38248 -1;43851 -1;32199 -1;38175 -1;38484 -1;43906 -1;38247 -1;38473 -1;44818 -1;44853 -1;43853 -1;43896 -1;44859 -1;44888 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12313 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (161733) 16777216, degreeTerms% "12313 1;12314 -1;22074 -1;23517 -1;32044 -1;43741 -1;25190 -1;32111 -1;34797 -1;43765 -1;28271 -2;32186 -2;38248 -2;43851 -2;32199 -2;38175 -2;38484 -2;43906 -2;38247 -1;38473 -1;44818 -1;44853 -1;43853 -1;43896 -1;44859 -1;44888 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12314 B14400.266;22074 B14400.328;23517 B14400.283;32044 B14400.307;43741 B14400.284;25190 B14400.319;32111 B14400.285;34797 B14400.308;43765 B14400.286;28271 B14400.342;32186 B14400.287;38248 B14400.309;43851 B14400.288;32199 B14400.320;38175 B14400.289;38484 B14400.310;43906 B14400.290;28271 B14400.341;32186 B14400.291;38248 B14400.311;43851 B14400.292;32199 B14400.321;38175 B14400.293;38484 B14400.312;43906 B14400.294;38247 B14400.327;38473 B14400.295;44818 B14400.313;44853 B14400.296;43853 B14400.322;43896 B14400.297;44859 B14400.314;44888 B14400.298"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12319 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-55215) 2097152, degreeTerms% "12319 1;12321 -1;21692 -1;23507 -2;25138 -1;32091 -4;25164 -2;32165 -4;38157 -4;34784 -1;38463 -2;43756 -2;43882 -4;43736 -1;43840 -2;44854 -1;44889 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12321 B14400.337;21692 B14400.267;23507 B14400.268;25138 B14400.269;32091 B14400.270;25164 B14400.271;32165 B14400.272;32091 B14400.273;38157 B14400.274;25164 B14400.275;32165 B14400.276;32091 B14400.277;38157 B14400.278;34784 B14400.279;38463 B14400.280;43756 B14400.281;43882 B14400.282;23507 B14400.283;43736 B14400.284;32091 B14400.285;43756 B14400.286;32165 B14400.287;43840 B14400.330;38157 B14400.338;43882 B14400.290;32165 B14400.291;43840 B14400.331;38157 B14400.339;43882 B14400.294;38463 B14400.295;44854 B14400.296;43882 B14400.297;44889 B14400.298"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12319 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1365003) 67108864, degreeTerms% "12319 1;12320 -1;22068 -1;23507 -1;25164 -1;32091 -1;28277 -2;32165 -4;38157 -2;38238 -3;38463 -3;43840 -3;43882 -3;32054 -1;43736 -1;34784 -1;43756 -1;44819 -1;44854 -2;44889 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12320 B14400.334;22068 B14400.299;23507 B14400.268;25164 B14400.300;32091 B14400.270;28277 B14400.301;32165 B14400.272;32165 B14400.302;38157 B14400.274;28277 B14400.303;32165 B14400.276;32165 B14400.304;38157 B14400.278;38238 B14400.305;38463 B14400.280;43840 B14400.306;43882 B14400.282;32054 B14400.307;43736 B14400.284;34784 B14400.308;43756 B14400.286;38238 B14400.332;43840 B14400.330;38463 B14400.310;43882 B14400.290;38238 B14400.333;43840 B14400.331;38463 B14400.312;43882 B14400.294;44819 B14400.313;44854 B14400.296;44854 B14400.314;44889 B14400.298"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12319 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-55215) 2097152, degreeTerms% "12319 1;12321 -1;21692 -1;25138 -1;25164 -2;32091 -4;23507 -2;32165 -4;38157 -4;43736 -1;43756 -2;43840 -2;43882 -4;34784 -1;38463 -2;44854 -1;44889 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12321 B14400.337;21692 B14400.267;23507 B14400.268;25138 B14400.269;32091 B14400.270;25164 B14400.271;32165 B14400.272;32091 B14400.273;38157 B14400.274;25164 B14400.275;32165 B14400.276;32091 B14400.277;38157 B14400.278;34784 B14400.279;38463 B14400.280;43756 B14400.281;43882 B14400.282;23507 B14400.283;43736 B14400.284;32091 B14400.285;43756 B14400.286;32165 B14400.287;43840 B14400.330;38157 B14400.338;43882 B14400.290;32165 B14400.291;43840 B14400.331;38157 B14400.339;43882 B14400.294;38463 B14400.295;44854 B14400.296;43882 B14400.297;44889 B14400.298"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12319 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1365003) 67108864, degreeTerms% "12319 1;12320 -1;22068 -1;25164 -1;28277 -2;32165 -4;23507 -1;32091 -1;38157 -2;32054 -1;34784 -1;38238 -3;38463 -3;43736 -1;43756 -1;43840 -3;43882 -3;44819 -1;44854 -2;44889 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12320 B14400.334;22068 B14400.299;23507 B14400.268;25164 B14400.300;32091 B14400.270;28277 B14400.301;32165 B14400.272;32165 B14400.302;38157 B14400.274;28277 B14400.303;32165 B14400.276;32165 B14400.304;38157 B14400.278;38238 B14400.305;38463 B14400.280;43840 B14400.306;43882 B14400.282;32054 B14400.307;43736 B14400.284;34784 B14400.308;43756 B14400.286;38238 B14400.332;43840 B14400.330;38463 B14400.310;43882 B14400.290;38238 B14400.333;43840 B14400.331;38463 B14400.312;43882 B14400.294;44819 B14400.313;44854 B14400.296;44854 B14400.314;44889 B14400.298"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14560
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14576

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12319 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1365003) 67108864, degreeTerms% "12319 1;12320 -1;22068 -1;25164 -1;28277 -2;32165 -4;23507 -1;32091 -1;38157 -2;32054 -1;34784 -1;38238 -3;38463 -3;43736 -1;43756 -1;43840 -3;43882 -3;44819 -1;44854 -2;44889 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12320 B14400.334;22068 B14400.299;23507 B14400.268;25164 B14400.300;32091 B14400.270;28277 B14400.301;32165 B14400.272;32165 B14400.302;38157 B14400.274;28277 B14400.303;32165 B14400.276;32165 B14400.304;38157 B14400.278;38238 B14400.305;38463 B14400.280;43840 B14400.306;43882 B14400.282;32054 B14400.307;43736 B14400.284;34784 B14400.308;43756 B14400.286;38238 B14400.332;43840 B14400.330;38463 B14400.310;43882 B14400.290;38238 B14400.333;43840 B14400.331;38463 B14400.312;43882 B14400.294;44819 B14400.313;44854 B14400.296;44854 B14400.314;44889 B14400.298"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12319 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1365003) 67108864, degreeTerms% "12319 1;12320 -1;22068 -1;23507 -1;32054 -1;43736 -1;25164 -1;32091 -1;34784 -1;43756 -1;28277 -2;32165 -4;38238 -3;43840 -3;38157 -2;38463 -3;43882 -3;44819 -1;44854 -2;44889 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12320 B14400.334;22068 B14400.299;23507 B14400.268;25164 B14400.300;32091 B14400.270;28277 B14400.301;32165 B14400.272;32165 B14400.302;38157 B14400.274;28277 B14400.303;32165 B14400.276;32165 B14400.304;38157 B14400.278;38238 B14400.305;38463 B14400.280;43840 B14400.306;43882 B14400.282;32054 B14400.307;43736 B14400.284;34784 B14400.308;43756 B14400.286;38238 B14400.332;43840 B14400.330;38463 B14400.310;43882 B14400.290;38238 B14400.333;43840 B14400.331;38463 B14400.312;43882 B14400.294;44819 B14400.313;44854 B14400.296;44854 B14400.314;44889 B14400.298"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12322 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-250143) 33554432, degreeTerms% "12322 1;12326 -1;21694 -1;23509 -2;25141 -1;32095 -2;25169 -2;32169 -4;32098 -2;38161 -4;34789 -1;38466 -2;43758 -1;43885 -2;43739 -1;43762 -1;43847 -2;43889 -2;44855 -1;44890 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12326 B14400.266;21694 B14400.267;23509 B14400.268;25141 B14400.269;32095 B14400.270;25169 B14400.271;32169 B14400.272;32098 B14400.273;38161 B14400.274;25169 B14400.275;32169 B14400.276;32098 B14400.277;38161 B14400.278;34789 B14400.279;38466 B14400.280;43758 B14400.281;43885 B14400.282;23509 B14400.283;43739 B14400.284;32095 B14400.285;43762 B14400.286;32169 B14400.287;43847 B14400.330;38161 B14400.289;43889 B14400.290;32169 B14400.291;43847 B14400.331;38161 B14400.293;43889 B14400.294;38466 B14400.295;44855 B14400.296;43885 B14400.297;44890 B14400.298"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12322 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (110289) 67108864, degreeTerms% "12322 1;12323 -1;22059 -1;23509 -1;25167 -1;32095 -1;28269 -2;32169 -2;32171 -2;38161 -2;38241 -1;38466 -1;43843 -1;43885 -1;32036 -1;43739 -1;34786 -1;43762 -1;38242 -2;43847 -2;38467 -2;43889 -2;44820 -1;44855 -1;44857 -1;44890 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12323 B14400.334;22059 B14400.299;23509 B14400.268;25167 B14400.300;32095 B14400.270;28269 B14400.301;32169 B14400.272;32171 B14400.302;38161 B14400.274;28269 B14400.303;32169 B14400.276;32171 B14400.304;38161 B14400.278;38241 B14400.305;38466 B14400.280;43843 B14400.306;43885 B14400.282;32036 B14400.307;43739 B14400.284;34786 B14400.308;43762 B14400.286;38242 B14400.332;43847 B14400.330;38467 B14400.310;43889 B14400.290;38242 B14400.333;43847 B14400.331;38467 B14400.312;43889 B14400.294;44820 B14400.313;44855 B14400.296;44857 B14400.314;44890 B14400.298"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12322 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (602595) 67108864, degreeTerms% "12322 1;12325 -1;21696 -1;25141 -1;25167 -2;32095 -2;23511 -2;32098 -2;32171 -4;38161 -4;43737 -1;43758 -1;43843 -2;43885 -2;34786 -1;43762 -1;38467 -2;43889 -2;44857 -1;44890 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12325 B14400.266;21696 B14400.315;25141 B14400.269;25167 B14400.300;32095 B14400.270;23511 B14400.316;32098 B14400.273;32171 B14400.302;38161 B14400.274;23511 B14400.317;32098 B14400.277;32171 B14400.304;38161 B14400.278;43737 B14400.318;43758 B14400.281;43843 B14400.306;43885 B14400.282;25167 B14400.319;32095 B14400.285;34786 B14400.308;43762 B14400.286;32171 B14400.320;38161 B14400.289;38467 B14400.310;43889 B14400.290;32171 B14400.321;38161 B14400.293;38467 B14400.312;43889 B14400.294;43843 B14400.322;43885 B14400.297;44857 B14400.314;44890 B14400.298"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12322 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-78139) 8388608, degreeTerms% "12322 1;12324 -1;22071 -1;25169 -1;28269 -2;32169 -2;23511 -1;32098 -1;32171 -2;38161 -2;32055 -1;34789 -1;38241 -2;38466 -2;43737 -1;43758 -1;43843 -2;43885 -2;38242 -1;43847 -1;38467 -1;43889 -1;44820 -1;44855 -1;44857 -1;44890 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12324 B14400.323;22071 B14400.324;25169 B14400.271;28269 B14400.301;32169 B14400.272;23511 B14400.316;32098 B14400.273;32171 B14400.302;38161 B14400.274;32055 B14400.325;34789 B14400.279;38241 B14400.305;38466 B14400.280;43737 B14400.318;43758 B14400.281;43843 B14400.306;43885 B14400.282;28269 B14400.326;32169 B14400.287;38242 B14400.332;43847 B14400.330;32171 B14400.320;38161 B14400.289;38467 B14400.310;43889 B14400.290;38241 B14400.327;38466 B14400.295;44820 B14400.313;44855 B14400.296;43843 B14400.322;43885 B14400.297;44857 B14400.314;44890 B14400.298"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-78139) 8388608, degreeTerms% "12322 1;12324 -1;22071 -1;25169 -1;28269 -2;32169 -2;23511 -1;32098 -1;32171 -2;38161 -2;32055 -1;34789 -1;38241 -2;38466 -2;43737 -1;43758 -1;43843 -2;43885 -2;38242 -1;43847 -1;38467 -1;43889 -1;44820 -1;44855 -1;44857 -1;44890 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12322 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (110289) 67108864, degreeTerms% "12322 1;12323 -1;22059 -1;23509 -1;32036 -1;43739 -1;25167 -1;32095 -1;34786 -1;43762 -1;28269 -2;32169 -2;38242 -2;43847 -2;32171 -2;38161 -2;38467 -2;43889 -2;38241 -1;38466 -1;44820 -1;44855 -1;43843 -1;43885 -1;44857 -1;44890 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12323 B14400.334;22059 B14400.299;23509 B14400.268;25167 B14400.300;32095 B14400.270;28269 B14400.301;32169 B14400.272;32171 B14400.302;38161 B14400.274;28269 B14400.303;32169 B14400.276;32171 B14400.304;38161 B14400.278;38241 B14400.305;38466 B14400.280;43843 B14400.306;43885 B14400.282;32036 B14400.307;43739 B14400.284;34786 B14400.308;43762 B14400.286;38242 B14400.332;43847 B14400.330;38467 B14400.310;43889 B14400.290;38242 B14400.333;43847 B14400.331;38467 B14400.312;43889 B14400.294;44820 B14400.313;44855 B14400.296;44857 B14400.314;44890 B14400.298"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12327 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-493393) 33554432, degreeTerms% "12327 1;12331 -1;21701 -1;23518 -2;25153 -1;32117 -2;25189 -2;32195 -4;32127 -2;38180 -4;34798 -1;38481 -2;43763 -1;43903 -2;43747 -1;43775 -1;43862 -2;43920 -2;44858 -1;44891 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12331 B14400.266;21701 B14400.267;23518 B14400.268;25153 B14400.269;32117 B14400.270;25189 B14400.271;32195 B14400.272;32127 B14400.273;38180 B14400.274;25189 B14400.275;32195 B14400.276;32127 B14400.277;38180 B14400.278;34798 B14400.279;38481 B14400.280;43763 B14400.281;43903 B14400.282;23518 B14400.283;43747 B14400.284;32117 B14400.285;43775 B14400.286;32195 B14400.287;43862 B14400.330;38180 B14400.289;43920 B14400.290;32195 B14400.291;43862 B14400.331;38180 B14400.293;43920 B14400.294;38481 B14400.295;44858 B14400.296;43903 B14400.297;44891 B14400.298"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12327 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-559985) 67108864, degreeTerms% "12327 1;12328 -1;22057 -1;23518 -1;25182 -1;32117 -1;28265 -2;32195 -2;32204 -2;38180 -2;38245 -1;38481 -1;43848 -1;43903 -1;32032 -1;43747 -1;34790 -1;43775 -1;38250 -2;43862 -2;38485 -2;43920 -2;44821 -1;44858 -1;44864 -1;44891 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12328 B14400.334;22057 B14400.299;23518 B14400.268;25182 B14400.300;32117 B14400.270;28265 B14400.301;32195 B14400.272;32204 B14400.302;38180 B14400.274;28265 B14400.303;32195 B14400.276;32204 B14400.304;38180 B14400.278;38245 B14400.335;38481 B14400.280;43848 B14400.336;43903 B14400.282;32032 B14400.307;43747 B14400.284;34790 B14400.308;43775 B14400.286;38250 B14400.332;43862 B14400.330;38485 B14400.310;43920 B14400.290;38250 B14400.333;43862 B14400.331;38485 B14400.312;43920 B14400.294;44821 B14400.313;44858 B14400.296;44864 B14400.314;44891 B14400.298"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12327 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-529301) 33554432, degreeTerms% "12327 1;12330 -1;21707 -1;25153 -1;25182 -2;32117 -2;23525 -2;32127 -2;32204 -4;38180 -4;43740 -1;43763 -1;43848 -2;43903 -2;34790 -1;43775 -1;38485 -2;43920 -2;44864 -1;44891 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12330 B14400.266;21707 B14400.315;25153 B14400.269;25182 B14400.300;32117 B14400.270;23525 B14400.316;32127 B14400.273;32204 B14400.302;38180 B14400.274;23525 B14400.317;32127 B14400.277;32204 B14400.304;38180 B14400.278;43740 B14400.318;43763 B14400.281;43848 B14400.336;43903 B14400.282;25182 B14400.319;32117 B14400.285;34790 B14400.308;43775 B14400.286;32204 B14400.320;38180 B14400.289;38485 B14400.310;43920 B14400.290;32204 B14400.321;38180 B14400.293;38485 B14400.312;43920 B14400.294;43848 B14400.343;43903 B14400.297;44864 B14400.314;44891 B14400.298"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12327 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (58719) 67108864, degreeTerms% "12327 1;12329 -1;22078 -1;25189 -1;28265 -2;32195 -2;23525 -1;32127 -1;32204 -2;38180 -2;32056 -1;34798 -1;38245 -2;38481 -2;43740 -1;43763 -1;43848 -2;43903 -2;38250 -1;43862 -1;38485 -1;43920 -1;44821 -1;44858 -1;44864 -1;44891 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12329 B14400.323;22078 B14400.324;25189 B14400.271;28265 B14400.301;32195 B14400.272;23525 B14400.316;32127 B14400.273;32204 B14400.302;38180 B14400.274;32056 B14400.325;34798 B14400.279;38245 B14400.335;38481 B14400.280;43740 B14400.318;43763 B14400.281;43848 B14400.336;43903 B14400.282;28265 B14400.326;32195 B14400.287;38250 B14400.332;43862 B14400.330;32204 B14400.320;38180 B14400.289;38485 B14400.310;43920 B14400.290;38245 B14400.344;38481 B14400.295;44821 B14400.313;44858 B14400.296;43848 B14400.343;43903 B14400.297;44864 B14400.314;44891 B14400.298"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (58719) 67108864, degreeTerms% "12327 1;12329 -1;22078 -1;25189 -1;28265 -2;32195 -2;23525 -1;32127 -1;32204 -2;38180 -2;32056 -1;34798 -1;38245 -2;38481 -2;43740 -1;43763 -1;43848 -2;43903 -2;38250 -1;43862 -1;38485 -1;43920 -1;44821 -1;44858 -1;44864 -1;44891 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12327 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-559985) 67108864, degreeTerms% "12327 1;12328 -1;22057 -1;23518 -1;32032 -1;43747 -1;25182 -1;32117 -1;34790 -1;43775 -1;28265 -2;32195 -2;38250 -2;43862 -2;32204 -2;38180 -2;38485 -2;43920 -2;38245 -1;38481 -1;44821 -1;44858 -1;43848 -1;43903 -1;44864 -1;44891 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12328 B14400.334;22057 B14400.299;23518 B14400.268;25182 B14400.300;32117 B14400.270;28265 B14400.301;32195 B14400.272;32204 B14400.302;38180 B14400.274;28265 B14400.303;32195 B14400.276;32204 B14400.304;38180 B14400.278;38245 B14400.335;38481 B14400.280;43848 B14400.336;43903 B14400.282;32032 B14400.307;43747 B14400.284;34790 B14400.308;43775 B14400.286;38250 B14400.332;43862 B14400.330;38485 B14400.310;43920 B14400.290;38250 B14400.333;43862 B14400.331;38485 B14400.312;43920 B14400.294;44821 B14400.313;44858 B14400.296;44864 B14400.314;44891 B14400.298"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12332 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-475889) 33554432, degreeTerms% "12332 1;12334 -1;21703 -1;23521 -2;25154 -1;32120 -4;25184 -2;32197 -4;38181 -4;34792 -1;38482 -2;43766 -2;43907 -4;43742 -1;43853 -2;44860 -1;44892 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12334 B14400.337;21703 B14400.267;23521 B14400.268;25154 B14400.269;32120 B14400.270;25184 B14400.271;32197 B14400.272;32120 B14400.273;38181 B14400.274;25184 B14400.275;32197 B14400.276;32120 B14400.277;38181 B14400.278;34792 B14400.279;38482 B14400.280;43766 B14400.281;43907 B14400.282;23521 B14400.283;43742 B14400.284;32120 B14400.285;43766 B14400.286;32197 B14400.287;43853 B14400.288;38181 B14400.338;43907 B14400.290;32197 B14400.291;43853 B14400.292;38181 B14400.339;43907 B14400.294;38482 B14400.295;44860 B14400.296;43907 B14400.297;44892 B14400.298"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5907, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12332 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-164133) 67108864, degreeTerms% "12332 1;12333 -1;22062 -1;23521 -1;25184 -1;32120 -1;28267 -2;32197 -4;38181 -2;38247 -3;38482 -3;43853 -3;43907 -3;32037 -1;43742 -1;34792 -1;43766 -1;44822 -1;44860 -2;44892 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12333 B14400.334;22062 B14400.299;23521 B14400.268;25184 B14400.300;32120 B14400.270;28267 B14400.301;32197 B14400.272;32197 B14400.302;38181 B14400.274;28267 B14400.303;32197 B14400.276;32197 B14400.304;38181 B14400.278;38247 B14400.335;38482 B14400.280;43853 B14400.336;43907 B14400.282;32037 B14400.307;43742 B14400.284;34792 B14400.308;43766 B14400.286;38247 B14400.309;43853 B14400.288;38482 B14400.310;43907 B14400.290;38247 B14400.311;43853 B14400.292;38482 B14400.312;43907 B14400.294;44822 B14400.313;44860 B14400.296;44860 B14400.314;44892 B14400.298"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05907.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.collectedTerms
  checked_eq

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

end EN.Certificate.ReplayDegreeRows.Rows14576
end
end
end
