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
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14592
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P023
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P047
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P057
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P065
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072
public import ENReplay.Keys.P073
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows14656

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12395 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-779309) 67108864, degreeTerms% "12395 1;12400 -1;21720 -1;23558 -2;25197 -1;32283 -2;25216 -1;32294 -2;32561 -1;38199 -2;25249 -1;32385 -2;34802 -1;38550 -2;34818 -1;38573 -2;43786 -1;44000 -2;43819 -1;43875 -1;43898 -1;44156 -1;44845 -1;44950 -1;44958 -1;45056 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12400 B14592.50;21720 B14592.51;23558 B14592.52;25197 B14592.53;32283 B14592.54;25216 B14592.55;32294 B14592.56;32561 B14592.57;38199 B14592.58;25249 B14592.59;32385 B14592.60;34802 B14592.61;38550 B14592.62;34818 B14592.63;38573 B14592.64;43786 B14592.65;44000 B14592.66;23558 B14592.67;43819 B14592.68;32283 B14592.69;43875 B14592.70;32294 B14592.71;43898 B14592.72;38199 B14592.73;44156 B14592.74;32385 B14592.75;44845 B14592.76;38550 B14592.77;44950 B14592.78;38573 B14592.79;44958 B14592.80;44000 B14592.81;45056 B14592.82"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12395 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-712629) 67108864, degreeTerms% "12395 1;12396 -1;22700 -1;23558 -1;28323 -1;32283 -1;28362 -1;32294 -1;33129 -1;38199 -1;31334 -1;32385 -1;38303 -1;38550 -1;38316 -1;38573 -1;43939 -1;44000 -1;38138 -1;43819 -1;38457 -1;43875 -1;38477 -1;43898 -1;40348 -1;44156 -1;44807 -1;44845 -1;44910 -1;44950 -1;44918 -1;44958 -1;45002 -1;45056 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12396 B14592.117;22700 B14592.83;23558 B14592.52;28323 B14592.84;32283 B14592.54;28362 B14592.85;32294 B14592.56;33129 B14592.86;38199 B14592.58;31334 B14592.87;32385 B14592.60;38303 B14592.88;38550 B14592.62;38316 B14592.89;38573 B14592.64;43939 B14592.90;44000 B14592.66;38138 B14592.114;43819 B14592.68;38457 B14592.92;43875 B14592.70;38477 B14592.93;43898 B14592.72;40348 B14592.94;44156 B14592.74;44807 B14592.115;44845 B14592.76;44910 B14592.96;44950 B14592.78;44918 B14592.97;44958 B14592.80;45002 B14592.98;45056 B14592.82"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12395 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (169611) 67108864, degreeTerms% "12395 1;12399 -1;22117 -1;25197 -1;28323 -2;32283 -2;23633 -1;32561 -1;33129 -2;38199 -2;32083 -1;34802 -1;38303 -2;38550 -2;43760 -1;43786 -1;43939 -2;44000 -2;38457 -1;43875 -1;40348 -1;44156 -1;44910 -1;44950 -1;45002 -1;45056 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12399 B14592.50;22117 B14592.100;25197 B14592.53;28323 B14592.84;32283 B14592.54;23633 B14592.101;32561 B14592.57;33129 B14592.86;38199 B14592.58;32083 B14592.102;34802 B14592.61;38303 B14592.88;38550 B14592.62;43760 B14592.103;43786 B14592.65;43939 B14592.90;44000 B14592.66;28323 B14592.104;32283 B14592.69;38457 B14592.92;43875 B14592.70;33129 B14592.105;38199 B14592.73;40348 B14592.94;44156 B14592.74;38303 B14592.106;38550 B14592.77;44910 B14592.96;44950 B14592.78;43939 B14592.107;44000 B14592.81;45002 B14592.98;45056 B14592.82"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12395 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-403741) 33554432, degreeTerms% "12395 1;12398 -1;22135 -1;25216 -1;28362 -2;32294 -2;23633 -1;32561 -1;33129 -2;38199 -2;32115 -1;34818 -1;38316 -2;38573 -2;43760 -1;43786 -1;43939 -2;44000 -2;38477 -1;43898 -1;40348 -1;44156 -1;44918 -1;44958 -1;45002 -1;45056 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12398 B14592.50;22135 B14592.116;25216 B14592.55;28362 B14592.85;32294 B14592.56;23633 B14592.101;32561 B14592.57;33129 B14592.86;38199 B14592.58;32115 B14592.109;34818 B14592.63;38316 B14592.89;38573 B14592.64;43760 B14592.103;43786 B14592.65;43939 B14592.90;44000 B14592.66;28362 B14592.113;32294 B14592.71;38477 B14592.93;43898 B14592.72;33129 B14592.105;38199 B14592.73;40348 B14592.94;44156 B14592.74;38316 B14592.111;38573 B14592.79;44918 B14592.97;44958 B14592.80;43939 B14592.107;44000 B14592.81;45002 B14592.98;45056 B14592.82"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12395 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-204083) 33554432, degreeTerms% "12395 1;12397 -1;24272 -1;25249 -1;31334 -2;32385 -2;32083 -1;34802 -1;38303 -2;38550 -2;32115 -1;34818 -1;38316 -2;38573 -2;43760 -1;43786 -1;43939 -2;44000 -2;44807 -1;44845 -1;44910 -1;44950 -1;44918 -1;44958 -1;45002 -1;45056 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12397 B14592.50;24272 B14592.108;25249 B14592.59;31334 B14592.87;32385 B14592.60;32083 B14592.102;34802 B14592.61;38303 B14592.88;38550 B14592.62;32115 B14592.109;34818 B14592.63;38316 B14592.89;38573 B14592.64;43760 B14592.103;43786 B14592.65;43939 B14592.90;44000 B14592.66;31334 B14592.110;32385 B14592.75;44807 B14592.115;44845 B14592.76;38303 B14592.106;38550 B14592.77;44910 B14592.96;44950 B14592.78;38316 B14592.111;38573 B14592.79;44918 B14592.97;44958 B14592.80;43939 B14592.107;44000 B14592.81;45002 B14592.98;45056 B14592.82"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12395 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-712629) 67108864, degreeTerms% "12395 1;12396 -1;22700 -1;23558 -1;38138 -1;43819 -1;28323 -1;32283 -1;38457 -1;43875 -1;28362 -1;32294 -1;38477 -1;43898 -1;33129 -1;38199 -1;40348 -1;44156 -1;31334 -1;32385 -1;44807 -1;44845 -1;38303 -1;38550 -1;44910 -1;44950 -1;38316 -1;38573 -1;44918 -1;44958 -1;43939 -1;44000 -1;45002 -1;45056 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12396 B14592.117;22700 B14592.83;23558 B14592.52;28323 B14592.84;32283 B14592.54;28362 B14592.85;32294 B14592.56;33129 B14592.86;38199 B14592.58;31334 B14592.87;32385 B14592.60;38303 B14592.88;38550 B14592.62;38316 B14592.89;38573 B14592.64;43939 B14592.90;44000 B14592.66;38138 B14592.114;43819 B14592.68;38457 B14592.92;43875 B14592.70;38477 B14592.93;43898 B14592.72;40348 B14592.94;44156 B14592.74;44807 B14592.115;44845 B14592.76;44910 B14592.96;44950 B14592.78;44918 B14592.97;44958 B14592.80;45002 B14592.98;45056 B14592.82"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12401 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1527747) 67108864, degreeTerms% "12401 1;12406 -1;21721 -1;23559 -2;25200 -1;32285 -2;25213 -1;32292 -2;32564 -1;38201 -2;25250 -1;32386 -2;34804 -1;38554 -2;34815 -1;38569 -2;43788 -1;44001 -2;43821 -1;43877 -1;43891 -1;44159 -1;44846 -1;44952 -1;44956 -1;45057 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12406 B14592.50;21721 B14592.51;23559 B14592.52;25200 B14592.53;32285 B14592.54;25213 B14592.55;32292 B14592.56;32564 B14592.57;38201 B14592.58;25250 B14592.59;32386 B14592.60;34804 B14592.61;38554 B14592.62;34815 B14592.63;38569 B14592.64;43788 B14592.65;44001 B14592.66;23559 B14592.67;43821 B14592.68;32285 B14592.69;43877 B14592.70;32292 B14592.71;43891 B14592.72;38201 B14592.73;44159 B14592.74;32386 B14592.75;44846 B14592.76;38554 B14592.77;44952 B14592.78;38569 B14592.79;44956 B14592.80;44001 B14592.81;45057 B14592.82"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12401 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-592547) 67108864, degreeTerms% "12401 1;12402 -1;22701 -1;23559 -1;28329 -1;32285 -1;28336 -1;32292 -1;33132 -1;38201 -1;31335 -1;32386 -1;38307 -1;38554 -1;38312 -1;38569 -1;43940 -1;44001 -1;38140 -1;43821 -1;38459 -1;43877 -1;38471 -1;43891 -1;40351 -1;44159 -1;44809 -1;44846 -1;44912 -1;44952 -1;44916 -1;44956 -1;45003 -1;45057 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12402 B14592.117;22701 B14592.83;23559 B14592.52;28329 B14592.84;32285 B14592.54;28336 B14592.85;32292 B14592.56;33132 B14592.86;38201 B14592.58;31335 B14592.87;32386 B14592.60;38307 B14592.88;38554 B14592.62;38312 B14592.89;38569 B14592.64;43940 B14592.90;44001 B14592.66;38140 B14592.114;43821 B14592.68;38459 B14592.92;43877 B14592.70;38471 B14592.93;43891 B14592.72;40351 B14592.94;44159 B14592.74;44809 B14592.115;44846 B14592.76;44912 B14592.96;44952 B14592.78;44916 B14592.97;44956 B14592.80;45003 B14592.98;45057 B14592.82"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12401 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-756277) 33554432, degreeTerms% "12401 1;12405 -1;22120 -1;25200 -1;28329 -2;32285 -2;23635 -1;32564 -1;33132 -2;38201 -2;32094 -1;34804 -1;38307 -2;38554 -2;43761 -1;43788 -1;43940 -2;44001 -2;38459 -1;43877 -1;40351 -1;44159 -1;44912 -1;44952 -1;45003 -1;45057 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12405 B14592.50;22120 B14592.100;25200 B14592.53;28329 B14592.84;32285 B14592.54;23635 B14592.101;32564 B14592.57;33132 B14592.86;38201 B14592.58;32094 B14592.102;34804 B14592.61;38307 B14592.88;38554 B14592.62;43761 B14592.103;43788 B14592.65;43940 B14592.90;44001 B14592.66;28329 B14592.104;32285 B14592.69;38459 B14592.92;43877 B14592.70;33132 B14592.105;38201 B14592.73;40351 B14592.94;44159 B14592.74;38307 B14592.106;38554 B14592.77;44912 B14592.96;44952 B14592.78;43940 B14592.107;44001 B14592.81;45003 B14592.98;45057 B14592.82"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12401 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-49099) 2097152, degreeTerms% "12401 1;12404 -1;22125 -1;25213 -1;28336 -2;32292 -2;23635 -1;32564 -1;33132 -2;38201 -2;32089 -1;34815 -1;38312 -2;38569 -2;43761 -1;43788 -1;43940 -2;44001 -2;38471 -1;43891 -1;40351 -1;44159 -1;44916 -1;44956 -1;45003 -1;45057 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12404 B14592.50;22125 B14592.116;25213 B14592.55;28336 B14592.85;32292 B14592.56;23635 B14592.101;32564 B14592.57;33132 B14592.86;38201 B14592.58;32089 B14592.109;34815 B14592.63;38312 B14592.89;38569 B14592.64;43761 B14592.103;43788 B14592.65;43940 B14592.90;44001 B14592.66;28336 B14592.113;32292 B14592.71;38471 B14592.93;43891 B14592.72;33132 B14592.105;38201 B14592.73;40351 B14592.94;44159 B14592.74;38312 B14592.111;38569 B14592.79;44916 B14592.97;44956 B14592.80;43940 B14592.107;44001 B14592.81;45003 B14592.98;45057 B14592.82"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12401 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1364069) 67108864, degreeTerms% "12401 1;12403 -1;24273 -1;25250 -1;31335 -2;32386 -2;32094 -1;34804 -1;38307 -2;38554 -2;32089 -1;34815 -1;38312 -2;38569 -2;43761 -1;43788 -1;43940 -2;44001 -2;44809 -1;44846 -1;44912 -1;44952 -1;44916 -1;44956 -1;45003 -1;45057 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12403 B14592.50;24273 B14592.118;25250 B14592.59;31335 B14592.87;32386 B14592.60;32094 B14592.102;34804 B14592.61;38307 B14592.88;38554 B14592.62;32089 B14592.109;34815 B14592.63;38312 B14592.89;38569 B14592.64;43761 B14592.103;43788 B14592.65;43940 B14592.90;44001 B14592.66;31335 B14592.110;32386 B14592.75;44809 B14592.115;44846 B14592.76;38307 B14592.106;38554 B14592.77;44912 B14592.96;44952 B14592.78;38312 B14592.111;38569 B14592.79;44916 B14592.97;44956 B14592.80;43940 B14592.107;44001 B14592.81;45003 B14592.98;45057 B14592.82"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12401 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-592547) 67108864, degreeTerms% "12401 1;12402 -1;22701 -1;23559 -1;38140 -1;43821 -1;28329 -1;32285 -1;38459 -1;43877 -1;28336 -1;32292 -1;38471 -1;43891 -1;33132 -1;38201 -1;40351 -1;44159 -1;31335 -1;32386 -1;44809 -1;44846 -1;38307 -1;38554 -1;44912 -1;44952 -1;38312 -1;38569 -1;44916 -1;44956 -1;43940 -1;44001 -1;45003 -1;45057 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12402 B14592.117;22701 B14592.83;23559 B14592.52;28329 B14592.84;32285 B14592.54;28336 B14592.85;32292 B14592.56;33132 B14592.86;38201 B14592.58;31335 B14592.87;32386 B14592.60;38307 B14592.88;38554 B14592.62;38312 B14592.89;38569 B14592.64;43940 B14592.90;44001 B14592.66;38140 B14592.114;43821 B14592.68;38459 B14592.92;43877 B14592.70;38471 B14592.93;43891 B14592.72;40351 B14592.94;44159 B14592.74;44809 B14592.115;44846 B14592.76;44912 B14592.96;44952 B14592.78;44916 B14592.97;44956 B14592.80;45003 B14592.98;45057 B14592.82"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12407 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-742625) 67108864, degreeTerms% "12407 1;12411 -1;21726 -1;23566 -2;25235 -2;32316 -4;32586 -1;38220 -2;25267 -1;32407 -2;34833 -2;38589 -4;43789 -1;44015 -2;43832 -1;43920 -2;44177 -1;44858 -1;44959 -2;45058 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12411 B14592.50;21726 B14592.51;23566 B14592.52;25235 B14592.53;32316 B14592.54;25235 B14592.55;32316 B14592.56;32586 B14592.57;38220 B14592.58;25267 B14592.59;32407 B14592.60;34833 B14592.61;38589 B14592.62;34833 B14592.63;38589 B14592.64;43789 B14592.65;44015 B14592.66;23566 B14592.67;43832 B14592.68;32316 B14592.69;43920 B14592.70;32316 B14592.71;43920 B14592.72;38220 B14592.73;44177 B14592.74;32407 B14592.75;44858 B14592.76;38589 B14592.77;44959 B14592.78;38589 B14592.79;44959 B14592.80;44015 B14592.81;45058 B14592.82"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12407 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-51293) 16777216, degreeTerms% "12407 1;12408 -1;22685 -1;23566 -1;28352 -2;32316 -2;33155 -1;38220 -1;31325 -1;32407 -1;38332 -2;38589 -2;43954 -1;44015 -1;38131 -1;43832 -1;38485 -2;43920 -2;40359 -1;44177 -1;44821 -1;44858 -1;44919 -2;44959 -2;45004 -1;45058 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12408 B14592.117;22685 B14592.83;23566 B14592.52;28352 B14592.84;32316 B14592.54;28352 B14592.85;32316 B14592.56;33155 B14592.86;38220 B14592.58;31325 B14592.87;32407 B14592.60;38332 B14592.88;38589 B14592.62;38332 B14592.89;38589 B14592.64;43954 B14592.90;44015 B14592.66;38131 B14592.91;43832 B14592.68;38485 B14592.92;43920 B14592.70;38485 B14592.93;43920 B14592.72;40359 B14592.94;44177 B14592.74;44821 B14592.95;44858 B14592.76;44919 B14592.96;44959 B14592.78;44919 B14592.97;44959 B14592.80;45004 B14592.98;45058 B14592.82"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12407 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-137693) 8388608, degreeTerms% "12407 1;12410 -1;22144 -1;25235 -1;28352 -2;32316 -2;23647 -1;32586 -1;33155 -2;38220 -2;32127 -1;34833 -1;38332 -2;38589 -2;43763 -1;43789 -1;43954 -2;44015 -2;38485 -1;43920 -1;40359 -1;44177 -1;44919 -1;44959 -1;45004 -1;45058 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12410 B14592.99;22144 B14592.100;25235 B14592.53;28352 B14592.84;32316 B14592.54;23647 B14592.101;32586 B14592.57;33155 B14592.86;38220 B14592.58;32127 B14592.102;34833 B14592.61;38332 B14592.88;38589 B14592.62;43763 B14592.103;43789 B14592.65;43954 B14592.90;44015 B14592.66;28352 B14592.104;32316 B14592.69;38485 B14592.92;43920 B14592.70;33155 B14592.105;38220 B14592.73;40359 B14592.94;44177 B14592.74;38332 B14592.106;38589 B14592.77;44919 B14592.96;44959 B14592.78;43954 B14592.107;44015 B14592.81;45004 B14592.98;45058 B14592.82"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-137693) 8388608, degreeTerms% "12407 1;12410 -1;22144 -1;25235 -1;28352 -2;32316 -2;23647 -1;32586 -1;33155 -2;38220 -2;32127 -1;34833 -1;38332 -2;38589 -2;43763 -1;43789 -1;43954 -2;44015 -2;38485 -1;43920 -1;40359 -1;44177 -1;44919 -1;44959 -1;45004 -1;45058 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows14656
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14672

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12407 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-120849) 67108864, degreeTerms% "12407 1;12409 -1;24290 -1;25267 -1;31325 -2;32407 -2;32127 -2;34833 -2;38332 -4;38589 -4;43763 -1;43789 -1;43954 -2;44015 -2;44821 -1;44858 -1;44919 -2;44959 -2;45004 -1;45058 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12409 B14592.50;24290 B14592.108;25267 B14592.59;31325 B14592.87;32407 B14592.60;32127 B14592.102;34833 B14592.61;38332 B14592.88;38589 B14592.62;32127 B14592.109;34833 B14592.63;38332 B14592.89;38589 B14592.64;43763 B14592.103;43789 B14592.65;43954 B14592.90;44015 B14592.66;31325 B14592.110;32407 B14592.75;44821 B14592.95;44858 B14592.76;38332 B14592.106;38589 B14592.77;44919 B14592.96;44959 B14592.78;38332 B14592.111;38589 B14592.79;44919 B14592.97;44959 B14592.80;43954 B14592.107;44015 B14592.81;45004 B14592.98;45058 B14592.82"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12407 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-51293) 16777216, degreeTerms% "12407 1;12408 -1;22685 -1;23566 -1;38131 -1;43832 -1;28352 -2;32316 -2;38485 -2;43920 -2;33155 -1;38220 -1;40359 -1;44177 -1;31325 -1;32407 -1;44821 -1;44858 -1;38332 -2;38589 -2;44919 -2;44959 -2;43954 -1;44015 -1;45004 -1;45058 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12408 B14592.117;22685 B14592.83;23566 B14592.52;28352 B14592.84;32316 B14592.54;28352 B14592.85;32316 B14592.56;33155 B14592.86;38220 B14592.58;31325 B14592.87;32407 B14592.60;38332 B14592.88;38589 B14592.62;38332 B14592.89;38589 B14592.64;43954 B14592.90;44015 B14592.66;38131 B14592.91;43832 B14592.68;38485 B14592.92;43920 B14592.70;38485 B14592.93;43920 B14592.72;40359 B14592.94;44177 B14592.74;44821 B14592.95;44858 B14592.76;44919 B14592.96;44959 B14592.78;44919 B14592.97;44959 B14592.80;45004 B14592.98;45058 B14592.82"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12412 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-457893) 16777216, degreeTerms% "12412 1;12416 -1;21727 -1;23568 -2;25226 -2;32317 -4;32558 -1;38221 -2;25268 -1;32410 -2;34829 -2;38592 -4;43790 -1;44018 -2;43817 -1;43872 -2;44153 -1;44860 -1;44960 -2;45059 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12416 B14592.50;21727 B14592.51;23568 B14592.52;25226 B14592.53;32317 B14592.54;25226 B14592.55;32317 B14592.56;32558 B14592.57;38221 B14592.58;25268 B14592.59;32410 B14592.60;34829 B14592.61;38592 B14592.62;34829 B14592.63;38592 B14592.64;43790 B14592.65;44018 B14592.66;23568 B14592.67;43817 B14592.68;32317 B14592.69;43872 B14592.70;32317 B14592.71;43872 B14592.72;38221 B14592.73;44153 B14592.74;32410 B14592.75;44860 B14592.76;38592 B14592.77;44960 B14592.119;38592 B14592.79;44960 B14592.120;44018 B14592.81;45059 B14592.82"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12412 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-930143) 67108864, degreeTerms% "12412 1;12413 -1;22689 -1;23568 -1;28317 -2;32317 -2;33124 -1;38221 -1;31330 -1;32410 -1;38335 -2;38592 -2;43957 -1;44018 -1;38134 -1;43817 -1;38452 -2;43872 -2;40344 -1;44153 -1;44822 -1;44860 -1;44920 -2;44960 -2;45005 -1;45059 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12413 B14592.117;22689 B14592.83;23568 B14592.52;28317 B14592.84;32317 B14592.54;28317 B14592.85;32317 B14592.56;33124 B14592.86;38221 B14592.58;31330 B14592.87;32410 B14592.60;38335 B14592.88;38592 B14592.62;38335 B14592.89;38592 B14592.64;43957 B14592.90;44018 B14592.66;38134 B14592.114;43817 B14592.68;38452 B14592.92;43872 B14592.70;38452 B14592.93;43872 B14592.72;40344 B14592.94;44153 B14592.74;44822 B14592.115;44860 B14592.76;44920 B14592.121;44960 B14592.119;44920 B14592.122;44960 B14592.120;45005 B14592.98;45059 B14592.82"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12412 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-868855) 67108864, degreeTerms% "12412 1;12415 -1;22115 -1;25226 -1;28317 -2;32317 -2;23631 -1;32558 -1;33124 -2;38221 -2;32105 -1;34829 -1;38335 -2;38592 -2;43764 -1;43790 -1;43957 -2;44018 -2;38452 -1;43872 -1;40344 -1;44153 -1;44920 -1;44960 -1;45005 -1;45059 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12415 B14592.99;22115 B14592.100;25226 B14592.53;28317 B14592.84;32317 B14592.54;23631 B14592.101;32558 B14592.57;33124 B14592.86;38221 B14592.58;32105 B14592.102;34829 B14592.61;38335 B14592.88;38592 B14592.62;43764 B14592.103;43790 B14592.65;43957 B14592.90;44018 B14592.66;28317 B14592.104;32317 B14592.69;38452 B14592.92;43872 B14592.70;33124 B14592.105;38221 B14592.73;40344 B14592.94;44153 B14592.74;38335 B14592.106;38592 B14592.77;44920 B14592.121;44960 B14592.119;43957 B14592.107;44018 B14592.81;45005 B14592.98;45059 B14592.82"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-868855) 67108864, degreeTerms% "12412 1;12415 -1;22115 -1;25226 -1;28317 -2;32317 -2;23631 -1;32558 -1;33124 -2;38221 -2;32105 -1;34829 -1;38335 -2;38592 -2;43764 -1;43790 -1;43957 -2;44018 -2;38452 -1;43872 -1;40344 -1;44153 -1;44920 -1;44960 -1;45005 -1;45059 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12412 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-193899) 16777216, degreeTerms% "12412 1;12414 -1;24291 -1;25268 -1;31330 -2;32410 -2;32105 -2;34829 -2;38335 -4;38592 -4;43764 -1;43790 -1;43957 -2;44018 -2;44822 -1;44860 -1;44920 -2;44960 -2;45005 -1;45059 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12414 B14592.50;24291 B14592.108;25268 B14592.59;31330 B14592.87;32410 B14592.60;32105 B14592.102;34829 B14592.61;38335 B14592.88;38592 B14592.62;32105 B14592.109;34829 B14592.63;38335 B14592.89;38592 B14592.64;43764 B14592.103;43790 B14592.65;43957 B14592.90;44018 B14592.66;31330 B14592.110;32410 B14592.75;44822 B14592.115;44860 B14592.76;38335 B14592.106;38592 B14592.77;44920 B14592.121;44960 B14592.119;38335 B14592.111;38592 B14592.79;44920 B14592.122;44960 B14592.120;43957 B14592.107;44018 B14592.81;45005 B14592.98;45059 B14592.82"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12412 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-930143) 67108864, degreeTerms% "12412 1;12413 -1;22689 -1;23568 -1;38134 -1;43817 -1;28317 -2;32317 -2;38452 -2;43872 -2;33124 -1;38221 -1;40344 -1;44153 -1;31330 -1;32410 -1;44822 -1;44860 -1;38335 -2;38592 -2;44920 -2;44960 -2;43957 -1;44018 -1;45005 -1;45059 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12413 B14592.117;22689 B14592.83;23568 B14592.52;28317 B14592.84;32317 B14592.54;28317 B14592.85;32317 B14592.56;33124 B14592.86;38221 B14592.58;31330 B14592.87;32410 B14592.60;38335 B14592.88;38592 B14592.62;38335 B14592.89;38592 B14592.64;43957 B14592.90;44018 B14592.66;38134 B14592.114;43817 B14592.68;38452 B14592.92;43872 B14592.70;38452 B14592.93;43872 B14592.72;40344 B14592.94;44153 B14592.74;44822 B14592.115;44860 B14592.76;44920 B14592.121;44960 B14592.119;44920 B14592.122;44960 B14592.120;45005 B14592.98;45059 B14592.82"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12417 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-276747) 16777216, degreeTerms% "12417 1;12422 -1;21728 -1;23569 -2;25230 -1;32318 -2;25236 -1;32320 -2;32579 -1;38223 -2;25262 -1;32408 -2;34824 -1;38590 -2;34832 -1;38594 -2;43791 -1;44019 -2;43827 -1;43896 -1;43907 -1;44168 -1;44859 -1;44960 -1;44961 -1;45060 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12422 B14592.50;21728 B14592.51;23569 B14592.52;25230 B14592.53;32318 B14592.54;25236 B14592.55;32320 B14592.56;32579 B14592.57;38223 B14592.58;25262 B14592.59;32408 B14592.60;34824 B14592.61;38590 B14592.62;34832 B14592.63;38594 B14592.64;43791 B14592.65;44019 B14592.66;23569 B14592.67;43827 B14592.68;32318 B14592.69;43896 B14592.70;32320 B14592.71;43907 B14592.72;38223 B14592.73;44168 B14592.74;32408 B14592.75;44859 B14592.76;38590 B14592.77;44960 B14592.78;38594 B14592.79;44961 B14592.80;44019 B14592.81;45060 B14592.82"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12417 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-728235) 67108864, degreeTerms% "12417 1;12418 -1;22690 -1;23569 -1;28334 -1;32318 -1;28355 -1;32320 -1;33148 -1;38223 -1;31328 -1;32408 -1;38333 -1;38590 -1;38337 -1;38594 -1;43958 -1;44019 -1;38136 -1;43827 -1;38473 -1;43896 -1;38482 -1;43907 -1;40357 -1;44168 -1;44818 -1;44859 -1;44920 -1;44960 -1;44921 -1;44961 -1;45006 -1;45060 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12418 B14592.117;22690 B14592.83;23569 B14592.52;28334 B14592.84;32318 B14592.54;28355 B14592.85;32320 B14592.56;33148 B14592.86;38223 B14592.58;31328 B14592.87;32408 B14592.60;38333 B14592.88;38590 B14592.62;38337 B14592.89;38594 B14592.64;43958 B14592.90;44019 B14592.66;38136 B14592.91;43827 B14592.68;38473 B14592.92;43896 B14592.70;38482 B14592.93;43907 B14592.72;40357 B14592.94;44168 B14592.74;44818 B14592.115;44859 B14592.76;44920 B14592.96;44960 B14592.78;44921 B14592.97;44961 B14592.80;45006 B14592.98;45060 B14592.82"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12417 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (155245) 67108864, degreeTerms% "12417 1;12421 -1;22128 -1;25230 -1;28334 -2;32318 -2;23643 -1;32579 -1;33148 -2;38223 -2;32090 -1;34824 -1;38333 -2;38590 -2;43765 -1;43791 -1;43958 -2;44019 -2;38473 -1;43896 -1;40357 -1;44168 -1;44920 -1;44960 -1;45006 -1;45060 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12421 B14592.50;22128 B14592.100;25230 B14592.53;28334 B14592.84;32318 B14592.54;23643 B14592.101;32579 B14592.57;33148 B14592.86;38223 B14592.58;32090 B14592.102;34824 B14592.61;38333 B14592.88;38590 B14592.62;43765 B14592.103;43791 B14592.65;43958 B14592.90;44019 B14592.66;28334 B14592.104;32318 B14592.69;38473 B14592.92;43896 B14592.70;33148 B14592.105;38223 B14592.73;40357 B14592.94;44168 B14592.74;38333 B14592.106;38590 B14592.77;44920 B14592.96;44960 B14592.78;43958 B14592.107;44019 B14592.81;45006 B14592.98;45060 B14592.82"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12417 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (38397) 67108864, degreeTerms% "12417 1;12420 -1;22140 -1;25236 -1;28355 -2;32320 -2;23643 -1;32579 -1;33148 -2;38223 -2;32116 -1;34832 -1;38337 -2;38594 -2;43765 -1;43791 -1;43958 -2;44019 -2;38482 -1;43907 -1;40357 -1;44168 -1;44921 -1;44961 -1;45006 -1;45060 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12420 B14592.50;22140 B14592.116;25236 B14592.55;28355 B14592.85;32320 B14592.56;23643 B14592.101;32579 B14592.57;33148 B14592.86;38223 B14592.58;32116 B14592.109;34832 B14592.63;38337 B14592.89;38594 B14592.64;43765 B14592.103;43791 B14592.65;43958 B14592.90;44019 B14592.66;28355 B14592.113;32320 B14592.71;38482 B14592.93;43907 B14592.72;33148 B14592.105;38223 B14592.73;40357 B14592.94;44168 B14592.74;38337 B14592.111;38594 B14592.79;44921 B14592.97;44961 B14592.80;43958 B14592.107;44019 B14592.81;45006 B14592.98;45060 B14592.82"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12417 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (14149) 33554432, degreeTerms% "12417 1;12419 -1;24274 -1;25262 -1;31328 -2;32408 -2;32090 -1;34824 -1;38333 -2;38590 -2;32116 -1;34832 -1;38337 -2;38594 -2;43765 -1;43791 -1;43958 -2;44019 -2;44818 -1;44859 -1;44920 -1;44960 -1;44921 -1;44961 -1;45006 -1;45060 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12419 B14592.50;24274 B14592.108;25262 B14592.59;31328 B14592.87;32408 B14592.60;32090 B14592.102;34824 B14592.61;38333 B14592.88;38590 B14592.62;32116 B14592.109;34832 B14592.63;38337 B14592.89;38594 B14592.64;43765 B14592.103;43791 B14592.65;43958 B14592.90;44019 B14592.66;31328 B14592.110;32408 B14592.75;44818 B14592.115;44859 B14592.76;38333 B14592.106;38590 B14592.77;44920 B14592.96;44960 B14592.78;38337 B14592.111;38594 B14592.79;44921 B14592.97;44961 B14592.80;43958 B14592.107;44019 B14592.81;45006 B14592.98;45060 B14592.82"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12417 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-728235) 67108864, degreeTerms% "12417 1;12418 -1;22690 -1;23569 -1;38136 -1;43827 -1;28334 -1;32318 -1;38473 -1;43896 -1;28355 -1;32320 -1;38482 -1;43907 -1;33148 -1;38223 -1;40357 -1;44168 -1;31328 -1;32408 -1;44818 -1;44859 -1;38333 -1;38590 -1;44920 -1;44960 -1;38337 -1;38594 -1;44921 -1;44961 -1;43958 -1;44019 -1;45006 -1;45060 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12418 B14592.117;22690 B14592.83;23569 B14592.52;28334 B14592.84;32318 B14592.54;28355 B14592.85;32320 B14592.56;33148 B14592.86;38223 B14592.58;31328 B14592.87;32408 B14592.60;38333 B14592.88;38590 B14592.62;38337 B14592.89;38594 B14592.64;43958 B14592.90;44019 B14592.66;38136 B14592.91;43827 B14592.68;38473 B14592.92;43896 B14592.70;38482 B14592.93;43907 B14592.72;40357 B14592.94;44168 B14592.74;44818 B14592.115;44859 B14592.76;44920 B14592.96;44960 B14592.78;44921 B14592.97;44961 B14592.80;45006 B14592.98;45060 B14592.82"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12423 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-406255) 33554432, degreeTerms% "12423 1;12427 -1;21729 -1;23570 -2;25223 -2;32321 -4;32552 -1;38224 -2;25269 -1;32417 -2;34825 -2;38604 -4;43792 -1;44029 -2;43813 -1;43863 -2;44148 -1;44864 -1;44962 -2;45061 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12427 B14592.50;21729 B14592.51;23570 B14592.52;25223 B14592.53;32321 B14592.54;25223 B14592.55;32321 B14592.56;32552 B14592.57;38224 B14592.58;25269 B14592.59;32417 B14592.60;34825 B14592.61;38604 B14592.62;34825 B14592.63;38604 B14592.64;43792 B14592.65;44029 B14592.66;23570 B14592.67;43813 B14592.68;32321 B14592.69;43863 B14592.70;32321 B14592.71;43863 B14592.72;38224 B14592.73;44148 B14592.74;32417 B14592.75;44864 B14592.76;38604 B14592.77;44962 B14592.119;38604 B14592.79;44962 B14592.120;44029 B14592.81;45061 B14592.82"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12423 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-80035) 8388608, degreeTerms% "12423 1;12424 -1;22705 -1;23570 -1;28312 -2;32321 -2;33119 -1;38224 -1;31348 -1;32417 -1;38347 -2;38604 -2;43968 -1;44029 -1;38131 -1;43813 -1;38446 -2;43863 -2;40341 -1;44148 -1;44821 -1;44864 -1;44922 -2;44962 -2;45007 -1;45061 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12424 B14592.117;22705 B14592.83;23570 B14592.52;28312 B14592.84;32321 B14592.54;28312 B14592.85;32321 B14592.56;33119 B14592.86;38224 B14592.58;31348 B14592.87;32417 B14592.60;38347 B14592.88;38604 B14592.62;38347 B14592.89;38604 B14592.64;43968 B14592.90;44029 B14592.66;38131 B14592.114;43813 B14592.68;38446 B14592.92;43863 B14592.70;38446 B14592.93;43863 B14592.72;40341 B14592.94;44148 B14592.74;44821 B14592.115;44864 B14592.76;44922 B14592.121;44962 B14592.119;44922 B14592.122;44962 B14592.120;45007 B14592.98;45061 B14592.82"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14672
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14688

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12423 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-253297) 16777216, degreeTerms% "12423 1;12426 -1;22108 -1;25223 -1;28312 -2;32321 -2;23627 -1;32552 -1;33119 -2;38224 -2;32099 -1;34825 -1;38347 -2;38604 -2;43767 -1;43792 -1;43968 -2;44029 -2;38446 -1;43863 -1;40341 -1;44148 -1;44922 -1;44962 -1;45007 -1;45061 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12426 B14592.99;22108 B14592.100;25223 B14592.53;28312 B14592.84;32321 B14592.54;23627 B14592.101;32552 B14592.57;33119 B14592.86;38224 B14592.58;32099 B14592.102;34825 B14592.61;38347 B14592.88;38604 B14592.62;43767 B14592.103;43792 B14592.65;43968 B14592.90;44029 B14592.66;28312 B14592.104;32321 B14592.69;38446 B14592.92;43863 B14592.70;33119 B14592.105;38224 B14592.73;40341 B14592.94;44148 B14592.74;38347 B14592.106;38604 B14592.77;44922 B14592.121;44962 B14592.119;43968 B14592.107;44029 B14592.81;45007 B14592.98;45061 B14592.82"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-253297) 16777216, degreeTerms% "12423 1;12426 -1;22108 -1;25223 -1;28312 -2;32321 -2;23627 -1;32552 -1;33119 -2;38224 -2;32099 -1;34825 -1;38347 -2;38604 -2;43767 -1;43792 -1;43968 -2;44029 -2;38446 -1;43863 -1;40341 -1;44148 -1;44922 -1;44962 -1;45007 -1;45061 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12423 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1087459) 67108864, degreeTerms% "12423 1;12425 -1;24292 -1;25269 -1;31348 -2;32417 -2;32099 -2;34825 -2;38347 -4;38604 -4;43767 -1;43792 -1;43968 -2;44029 -2;44821 -1;44864 -1;44922 -2;44962 -2;45007 -1;45061 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12425 B14592.50;24292 B14592.108;25269 B14592.59;31348 B14592.87;32417 B14592.60;32099 B14592.102;34825 B14592.61;38347 B14592.88;38604 B14592.62;32099 B14592.109;34825 B14592.63;38347 B14592.89;38604 B14592.64;43767 B14592.103;43792 B14592.65;43968 B14592.90;44029 B14592.66;31348 B14592.110;32417 B14592.75;44821 B14592.115;44864 B14592.76;38347 B14592.106;38604 B14592.77;44922 B14592.121;44962 B14592.119;38347 B14592.111;38604 B14592.79;44922 B14592.122;44962 B14592.120;43968 B14592.107;44029 B14592.81;45007 B14592.98;45061 B14592.82"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12423 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-80035) 8388608, degreeTerms% "12423 1;12424 -1;22705 -1;23570 -1;38131 -1;43813 -1;28312 -2;32321 -2;38446 -2;43863 -2;33119 -1;38224 -1;40341 -1;44148 -1;31348 -1;32417 -1;44821 -1;44864 -1;38347 -2;38604 -2;44922 -2;44962 -2;43968 -1;44029 -1;45007 -1;45061 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12424 B14592.117;22705 B14592.83;23570 B14592.52;28312 B14592.84;32321 B14592.54;28312 B14592.85;32321 B14592.56;33119 B14592.86;38224 B14592.58;31348 B14592.87;32417 B14592.60;38347 B14592.88;38604 B14592.62;38347 B14592.89;38604 B14592.64;43968 B14592.90;44029 B14592.66;38131 B14592.114;43813 B14592.68;38446 B14592.92;43863 B14592.70;38446 B14592.93;43863 B14592.72;40341 B14592.94;44148 B14592.74;44821 B14592.115;44864 B14592.76;44922 B14592.121;44962 B14592.119;44922 B14592.122;44962 B14592.120;45007 B14592.98;45061 B14592.82"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12428 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1547971) 67108864, degreeTerms% "12428 1;12433 -1;21730 -1;23571 -2;25224 -1;32322 -2;25227 -1;32324 -2;32555 -1;38226 -2;25263 -1;32414 -2;34822 -1;38597 -2;34827 -1;38606 -2;43794 -1;44030 -2;43815 -1;43866 -1;43868 -1;44150 -1;44863 -1;44963 -1;44964 -1;45062 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12433 B14592.50;21730 B14592.51;23571 B14592.52;25224 B14592.53;32322 B14592.54;25227 B14592.55;32324 B14592.56;32555 B14592.57;38226 B14592.58;25263 B14592.59;32414 B14592.60;34822 B14592.61;38597 B14592.62;34827 B14592.63;38606 B14592.64;43794 B14592.65;44030 B14592.66;23571 B14592.67;43815 B14592.68;32322 B14592.69;43866 B14592.70;32324 B14592.71;43868 B14592.72;38226 B14592.73;44150 B14592.74;32414 B14592.75;44863 B14592.76;38597 B14592.77;44963 B14592.78;38606 B14592.79;44964 B14592.120;44030 B14592.81;45062 B14592.82"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12428 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-556363) 67108864, degreeTerms% "12428 1;12429 -1;22706 -1;23571 -1;28314 -1;32322 -1;28320 -1;32324 -1;33122 -1;38226 -1;31345 -1;32414 -1;38340 -1;38597 -1;38349 -1;38606 -1;43969 -1;44030 -1;38133 -1;43815 -1;38449 -1;43866 -1;38451 -1;43868 -1;40343 -1;44150 -1;44816 -1;44863 -1;44923 -1;44963 -1;44924 -1;44964 -1;45008 -1;45062 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12429 B14592.117;22706 B14592.83;23571 B14592.52;28314 B14592.84;32322 B14592.54;28320 B14592.85;32324 B14592.56;33122 B14592.86;38226 B14592.58;31345 B14592.87;32414 B14592.60;38340 B14592.88;38597 B14592.62;38349 B14592.89;38606 B14592.64;43969 B14592.90;44030 B14592.66;38133 B14592.114;43815 B14592.68;38449 B14592.92;43866 B14592.70;38451 B14592.93;43868 B14592.72;40343 B14592.94;44150 B14592.74;44816 B14592.115;44863 B14592.76;44923 B14592.96;44963 B14592.78;44924 B14592.122;44964 B14592.120;45008 B14592.98;45062 B14592.82"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12428 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-602047) 67108864, degreeTerms% "12428 1;12432 -1;22110 -1;25224 -1;28314 -2;32322 -2;23629 -1;32555 -1;33122 -2;38226 -2;32084 -1;34822 -1;38340 -2;38597 -2;43768 -1;43794 -1;43969 -2;44030 -2;38449 -1;43866 -1;40343 -1;44150 -1;44923 -1;44963 -1;45008 -1;45062 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12432 B14592.50;22110 B14592.100;25224 B14592.53;28314 B14592.84;32322 B14592.54;23629 B14592.101;32555 B14592.57;33122 B14592.86;38226 B14592.58;32084 B14592.102;34822 B14592.61;38340 B14592.88;38597 B14592.62;43768 B14592.103;43794 B14592.65;43969 B14592.90;44030 B14592.66;28314 B14592.104;32322 B14592.69;38449 B14592.92;43866 B14592.70;33122 B14592.105;38226 B14592.73;40343 B14592.94;44150 B14592.74;38340 B14592.106;38597 B14592.77;44923 B14592.96;44963 B14592.78;43969 B14592.107;44030 B14592.81;45008 B14592.98;45062 B14592.82"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12428 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-788853) 67108864, degreeTerms% "12428 1;12431 -1;22113 -1;25227 -1;28320 -2;32324 -2;23629 -1;32555 -1;33122 -2;38226 -2;32101 -1;34827 -1;38349 -2;38606 -2;43768 -1;43794 -1;43969 -2;44030 -2;38451 -1;43868 -1;40343 -1;44150 -1;44924 -1;44964 -1;45008 -1;45062 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12431 B14592.50;22113 B14592.116;25227 B14592.55;28320 B14592.85;32324 B14592.56;23629 B14592.101;32555 B14592.57;33122 B14592.86;38226 B14592.58;32101 B14592.109;34827 B14592.63;38349 B14592.89;38606 B14592.64;43768 B14592.103;43794 B14592.65;43969 B14592.90;44030 B14592.66;28320 B14592.113;32324 B14592.71;38451 B14592.93;43868 B14592.72;33122 B14592.105;38226 B14592.73;40343 B14592.94;44150 B14592.74;38349 B14592.111;38606 B14592.79;44924 B14592.122;44964 B14592.120;43969 B14592.107;44030 B14592.81;45008 B14592.98;45062 B14592.82"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12428 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1124453) 67108864, degreeTerms% "12428 1;12430 -1;24275 -1;25263 -1;31345 -2;32414 -2;32084 -1;34822 -1;38340 -2;38597 -2;32101 -1;34827 -1;38349 -2;38606 -2;43768 -1;43794 -1;43969 -2;44030 -2;44816 -1;44863 -1;44923 -1;44963 -1;44924 -1;44964 -1;45008 -1;45062 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12430 B14592.50;24275 B14592.108;25263 B14592.59;31345 B14592.87;32414 B14592.60;32084 B14592.102;34822 B14592.61;38340 B14592.88;38597 B14592.62;32101 B14592.109;34827 B14592.63;38349 B14592.89;38606 B14592.64;43768 B14592.103;43794 B14592.65;43969 B14592.90;44030 B14592.66;31345 B14592.110;32414 B14592.75;44816 B14592.115;44863 B14592.76;38340 B14592.106;38597 B14592.77;44923 B14592.96;44963 B14592.78;38349 B14592.111;38606 B14592.79;44924 B14592.122;44964 B14592.120;43969 B14592.107;44030 B14592.81;45008 B14592.98;45062 B14592.82"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12428 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-556363) 67108864, degreeTerms% "12428 1;12429 -1;22706 -1;23571 -1;38133 -1;43815 -1;28314 -1;32322 -1;38449 -1;43866 -1;28320 -1;32324 -1;38451 -1;43868 -1;33122 -1;38226 -1;40343 -1;44150 -1;31345 -1;32414 -1;44816 -1;44863 -1;38340 -1;38597 -1;44923 -1;44963 -1;38349 -1;38606 -1;44924 -1;44964 -1;43969 -1;44030 -1;45008 -1;45062 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12429 B14592.117;22706 B14592.83;23571 B14592.52;28314 B14592.84;32322 B14592.54;28320 B14592.85;32324 B14592.56;33122 B14592.86;38226 B14592.58;31345 B14592.87;32414 B14592.60;38340 B14592.88;38597 B14592.62;38349 B14592.89;38606 B14592.64;43969 B14592.90;44030 B14592.66;38133 B14592.114;43815 B14592.68;38449 B14592.92;43866 B14592.70;38451 B14592.93;43868 B14592.72;40343 B14592.94;44150 B14592.74;44816 B14592.115;44863 B14592.76;44923 B14592.96;44963 B14592.78;44924 B14592.122;44964 B14592.120;45008 B14592.98;45062 B14592.82"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12434 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-185721) 33554432, degreeTerms% "12434 1;12439 -1;21731 -1;23572 -2;25228 -1;32325 -2;25237 -1;32330 -2;32575 -1;38231 -2;25259 -1;32411 -2;34821 -1;38595 -2;34830 -1;38609 -2;43796 -1;44031 -2;43824 -1;43890 -1;43903 -1;44164 -1;44861 -1;44962 -1;44965 -1;45063 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12439 B14592.50;21731 B14592.51;23572 B14592.52;25228 B14592.53;32325 B14592.54;25237 B14592.55;32330 B14592.56;32575 B14592.57;38231 B14592.58;25259 B14592.59;32411 B14592.60;34821 B14592.61;38595 B14592.62;34830 B14592.63;38609 B14592.64;43796 B14592.65;44031 B14592.66;23572 B14592.67;43824 B14592.68;32325 B14592.69;43890 B14592.70;32330 B14592.71;43903 B14592.72;38231 B14592.73;44164 B14592.74;32411 B14592.75;44861 B14592.76;38595 B14592.77;44962 B14592.78;38609 B14592.79;44965 B14592.80;44031 B14592.81;45063 B14592.82"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12434 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1705707) 67108864, degreeTerms% "12434 1;12435 -1;22707 -1;23572 -1;28331 -1;32325 -1;28364 -1;32330 -1;33145 -1;38231 -1;31342 -1;32411 -1;38338 -1;38595 -1;38352 -1;38609 -1;43970 -1;44031 -1;38143 -1;43824 -1;38470 -1;43890 -1;38481 -1;43903 -1;40355 -1;44164 -1;44813 -1;44861 -1;44922 -1;44962 -1;44925 -1;44965 -1;45009 -1;45063 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12435 B14592.117;22707 B14592.83;23572 B14592.52;28331 B14592.84;32325 B14592.54;28364 B14592.85;32330 B14592.56;33145 B14592.86;38231 B14592.58;31342 B14592.87;32411 B14592.60;38338 B14592.88;38595 B14592.62;38352 B14592.89;38609 B14592.64;43970 B14592.90;44031 B14592.66;38143 B14592.114;43824 B14592.68;38470 B14592.92;43890 B14592.70;38481 B14592.93;43903 B14592.72;40355 B14592.94;44164 B14592.74;44813 B14592.115;44861 B14592.76;44922 B14592.96;44962 B14592.78;44925 B14592.97;44965 B14592.80;45009 B14592.98;45063 B14592.82"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12434 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1543) 131072, degreeTerms% "12434 1;12438 -1;22123 -1;25228 -1;28331 -2;32325 -2;23638 -1;32575 -1;33145 -2;38231 -2;32082 -1;34821 -1;38338 -2;38595 -2;43770 -1;43796 -1;43970 -2;44031 -2;38470 -1;43890 -1;40355 -1;44164 -1;44922 -1;44962 -1;45009 -1;45063 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12438 B14592.50;22123 B14592.100;25228 B14592.53;28331 B14592.84;32325 B14592.54;23638 B14592.101;32575 B14592.57;33145 B14592.86;38231 B14592.58;32082 B14592.102;34821 B14592.61;38338 B14592.88;38595 B14592.62;43770 B14592.103;43796 B14592.65;43970 B14592.90;44031 B14592.66;28331 B14592.104;32325 B14592.69;38470 B14592.92;43890 B14592.70;33145 B14592.105;38231 B14592.73;40355 B14592.94;44164 B14592.74;38338 B14592.106;38595 B14592.77;44922 B14592.96;44962 B14592.78;43970 B14592.107;44031 B14592.81;45009 B14592.98;45063 B14592.82"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12434 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1484811) 67108864, degreeTerms% "12434 1;12437 -1;22138 -1;25237 -1;28364 -2;32330 -2;23638 -1;32575 -1;33145 -2;38231 -2;32112 -1;34830 -1;38352 -2;38609 -2;43770 -1;43796 -1;43970 -2;44031 -2;38481 -1;43903 -1;40355 -1;44164 -1;44925 -1;44965 -1;45009 -1;45063 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12437 B14592.50;22138 B14592.116;25237 B14592.55;28364 B14592.85;32330 B14592.56;23638 B14592.101;32575 B14592.57;33145 B14592.86;38231 B14592.58;32112 B14592.109;34830 B14592.63;38352 B14592.89;38609 B14592.64;43770 B14592.103;43796 B14592.65;43970 B14592.90;44031 B14592.66;28364 B14592.113;32330 B14592.71;38481 B14592.93;43903 B14592.72;33145 B14592.105;38231 B14592.73;40355 B14592.94;44164 B14592.74;38352 B14592.111;38609 B14592.79;44925 B14592.97;44965 B14592.80;43970 B14592.107;44031 B14592.81;45009 B14592.98;45063 B14592.82"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12434 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-102511) 16777216, degreeTerms% "12434 1;12436 -1;24268 -1;25259 -1;31342 -2;32411 -2;32082 -1;34821 -1;38338 -2;38595 -2;32112 -1;34830 -1;38352 -2;38609 -2;43770 -1;43796 -1;43970 -2;44031 -2;44813 -1;44861 -1;44922 -1;44962 -1;44925 -1;44965 -1;45009 -1;45063 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12436 B14592.50;24268 B14592.108;25259 B14592.59;31342 B14592.87;32411 B14592.60;32082 B14592.102;34821 B14592.61;38338 B14592.88;38595 B14592.62;32112 B14592.109;34830 B14592.63;38352 B14592.89;38609 B14592.64;43770 B14592.103;43796 B14592.65;43970 B14592.90;44031 B14592.66;31342 B14592.110;32411 B14592.75;44813 B14592.115;44861 B14592.76;38338 B14592.106;38595 B14592.77;44922 B14592.96;44962 B14592.78;38352 B14592.111;38609 B14592.79;44925 B14592.97;44965 B14592.80;43970 B14592.107;44031 B14592.81;45009 B14592.98;45063 B14592.82"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12434 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1705707) 67108864, degreeTerms% "12434 1;12435 -1;22707 -1;23572 -1;38143 -1;43824 -1;28331 -1;32325 -1;38470 -1;43890 -1;28364 -1;32330 -1;38481 -1;43903 -1;33145 -1;38231 -1;40355 -1;44164 -1;31342 -1;32411 -1;44813 -1;44861 -1;38338 -1;38595 -1;44922 -1;44962 -1;38352 -1;38609 -1;44925 -1;44965 -1;43970 -1;44031 -1;45009 -1;45063 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12435 B14592.117;22707 B14592.83;23572 B14592.52;28331 B14592.84;32325 B14592.54;28364 B14592.85;32330 B14592.56;33145 B14592.86;38231 B14592.58;31342 B14592.87;32411 B14592.60;38338 B14592.88;38595 B14592.62;38352 B14592.89;38609 B14592.64;43970 B14592.90;44031 B14592.66;38143 B14592.114;43824 B14592.68;38470 B14592.92;43890 B14592.70;38481 B14592.93;43903 B14592.72;40355 B14592.94;44164 B14592.74;44813 B14592.115;44861 B14592.76;44922 B14592.96;44962 B14592.78;44925 B14592.97;44965 B14592.80;45009 B14592.98;45063 B14592.82"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14688
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows14704

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12440 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-831883) 67108864, degreeTerms% "12440 1;12444 -1;21732 -1;23573 -2;25231 -2;32327 -4;32576 -1;38232 -2;25260 -1;32412 -2;34823 -2;38599 -4;43797 -1;44032 -2;43825 -1;43892 -2;44165 -1;44862 -1;44964 -2;45064 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12444 B14592.50;21732 B14592.51;23573 B14592.52;25231 B14592.53;32327 B14592.54;25231 B14592.55;32327 B14592.56;32576 B14592.57;38232 B14592.58;25260 B14592.59;32412 B14592.60;34823 B14592.61;38599 B14592.62;34823 B14592.63;38599 B14592.64;43797 B14592.65;44032 B14592.66;23573 B14592.67;43825 B14592.68;32327 B14592.69;43892 B14592.70;32327 B14592.71;43892 B14592.72;38232 B14592.73;44165 B14592.74;32412 B14592.75;44862 B14592.76;38599 B14592.77;44964 B14592.78;38599 B14592.79;44964 B14592.80;44032 B14592.81;45064 B14592.82"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12440 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-323335) 33554432, degreeTerms% "12440 1;12441 -1;22708 -1;23573 -1;28337 -2;32327 -2;33146 -1;38232 -1;31343 -1;32412 -1;38342 -2;38599 -2;43971 -1;44032 -1;38144 -1;43825 -1;38472 -2;43892 -2;40356 -1;44165 -1;44815 -1;44862 -1;44924 -2;44964 -2;45010 -1;45064 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12441 B14592.117;22708 B14592.83;23573 B14592.52;28337 B14592.84;32327 B14592.54;28337 B14592.85;32327 B14592.56;33146 B14592.86;38232 B14592.58;31343 B14592.87;32412 B14592.60;38342 B14592.88;38599 B14592.62;38342 B14592.89;38599 B14592.64;43971 B14592.90;44032 B14592.66;38144 B14592.114;43825 B14592.68;38472 B14592.92;43892 B14592.70;38472 B14592.93;43892 B14592.72;40356 B14592.94;44165 B14592.74;44815 B14592.115;44862 B14592.76;44924 B14592.96;44964 B14592.78;44924 B14592.97;44964 B14592.80;45010 B14592.98;45064 B14592.82"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12440 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1164895) 67108864, degreeTerms% "12440 1;12443 -1;22126 -1;25231 -1;28337 -2;32327 -2;23640 -1;32576 -1;33146 -2;38232 -2;32086 -1;34823 -1;38342 -2;38599 -2;43772 -1;43797 -1;43971 -2;44032 -2;38472 -1;43892 -1;40356 -1;44165 -1;44924 -1;44964 -1;45010 -1;45064 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12443 B14592.99;22126 B14592.100;25231 B14592.53;28337 B14592.84;32327 B14592.54;23640 B14592.101;32576 B14592.57;33146 B14592.86;38232 B14592.58;32086 B14592.102;34823 B14592.61;38342 B14592.88;38599 B14592.62;43772 B14592.103;43797 B14592.65;43971 B14592.90;44032 B14592.66;28337 B14592.104;32327 B14592.69;38472 B14592.92;43892 B14592.70;33146 B14592.105;38232 B14592.73;40356 B14592.94;44165 B14592.74;38342 B14592.106;38599 B14592.77;44924 B14592.96;44964 B14592.78;43971 B14592.107;44032 B14592.81;45010 B14592.98;45064 B14592.82"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1164895) 67108864, degreeTerms% "12440 1;12443 -1;22126 -1;25231 -1;28337 -2;32327 -2;23640 -1;32576 -1;33146 -2;38232 -2;32086 -1;34823 -1;38342 -2;38599 -2;43772 -1;43797 -1;43971 -2;44032 -2;38472 -1;43892 -1;40356 -1;44165 -1;44924 -1;44964 -1;45010 -1;45064 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12440 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-408327) 16777216, degreeTerms% "12440 1;12442 -1;24269 -1;25260 -1;31343 -2;32412 -2;32086 -2;34823 -2;38342 -4;38599 -4;43772 -1;43797 -1;43971 -2;44032 -2;44815 -1;44862 -1;44924 -2;44964 -2;45010 -1;45064 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12442 B14592.50;24269 B14592.108;25260 B14592.59;31343 B14592.87;32412 B14592.60;32086 B14592.102;34823 B14592.61;38342 B14592.88;38599 B14592.62;32086 B14592.109;34823 B14592.63;38342 B14592.89;38599 B14592.64;43772 B14592.103;43797 B14592.65;43971 B14592.90;44032 B14592.66;31343 B14592.110;32412 B14592.75;44815 B14592.115;44862 B14592.76;38342 B14592.106;38599 B14592.77;44924 B14592.96;44964 B14592.78;38342 B14592.111;38599 B14592.79;44924 B14592.97;44964 B14592.80;43971 B14592.107;44032 B14592.81;45010 B14592.98;45064 B14592.82"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5911, (2, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12440 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-323335) 33554432, degreeTerms% "12440 1;12441 -1;22708 -1;23573 -1;38144 -1;43825 -1;28337 -2;32327 -2;38472 -2;43892 -2;33146 -1;38232 -1;40356 -1;44165 -1;31343 -1;32412 -1;44815 -1;44862 -1;38342 -2;38599 -2;44924 -2;44964 -2;43971 -1;44032 -1;45010 -1;45064 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12441 B14592.117;22708 B14592.83;23573 B14592.52;28337 B14592.84;32327 B14592.54;28337 B14592.85;32327 B14592.56;33146 B14592.86;38232 B14592.58;31343 B14592.87;32412 B14592.60;38342 B14592.88;38599 B14592.62;38342 B14592.89;38599 B14592.64;43971 B14592.90;44032 B14592.66;38144 B14592.114;43825 B14592.68;38472 B14592.92;43892 B14592.70;38472 B14592.93;43892 B14592.72;40356 B14592.94;44165 B14592.74;44815 B14592.115;44862 B14592.76;44924 B14592.96;44964 B14592.78;44924 B14592.97;44964 B14592.80;45010 B14592.98;45064 B14592.82"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05911.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12445 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1685731) 67108864, degreeTerms% "12445 1;12449 -1;21733 -1;23590 -1;25278 -3;32466 -3;34842 -3;38661 -3;43798 -1;44106 -1;23601 -1;44795 -1;32502 -3;44874 -3;38698 -3;45020 -3;44130 -1;45089 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12449 B14592.123;21733 B14592.124;23590 B14592.125;25278 B14592.126;32466 B14592.127;25278 B14592.128;32466 B14592.129;34842 B14592.130;38661 B14592.131;25278 B14592.132;32466 B14592.133;34842 B14592.134;38661 B14592.135;34842 B14592.136;38661 B14592.137;43798 B14592.138;44106 B14592.139;23601 B14592.140;44795 B14592.141;32502 B14592.142;44874 B14592.143;32502 B14592.144;44874 B14592.145;38698 B14592.146;45020 B14592.147;32502 B14592.148;44874 B14592.149;38698 B14592.150;45020 B14592.151;38698 B14592.152;45020 B14592.153;44130 B14592.154;45089 B14592.155"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12445 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (629845) 33554432, degreeTerms% "12445 1;12448 -1;23217 -1;23590 -1;31650 -3;32466 -3;38395 -3;38661 -3;44050 -1;44106 -1;43818 -1;44795 -1;44840 -3;44874 -3;44966 -3;45020 -3;45065 -1;45089 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12448 B14592.123;23217 B14592.156;23590 B14592.125;31650 B14592.157;32466 B14592.127;31650 B14592.158;32466 B14592.129;38395 B14592.159;38661 B14592.131;31650 B14592.160;32466 B14592.133;38395 B14592.161;38661 B14592.135;38395 B14592.162;38661 B14592.137;44050 B14592.163;44106 B14592.139;43818 B14592.164;44795 B14592.141;44840 B14592.165;44874 B14592.143;44840 B14592.166;44874 B14592.145;44966 B14592.167;45020 B14592.147;44840 B14592.168;44874 B14592.149;44966 B14592.169;45020 B14592.151;44966 B14592.170;45020 B14592.153;45065 B14592.171;45089 B14592.155"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12445 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-15179) 8388608, degreeTerms% "12445 1;12447 -1;24313 -1;25278 -1;31650 -1;32466 -1;32580 -2;34842 -2;38395 -2;38661 -2;43776 -1;43798 -1;44050 -1;44106 -1;31687 -1;32502 -1;44840 -1;44874 -1;38422 -2;38698 -2;44966 -2;45020 -2;44066 -1;44130 -1;45065 -1;45089 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12447 B14592.172;24313 B14592.173;25278 B14592.126;31650 B14592.157;32466 B14592.127;32580 B14592.174;34842 B14592.130;38395 B14592.159;38661 B14592.131;32580 B14592.175;34842 B14592.134;38395 B14592.161;38661 B14592.135;43776 B14592.176;43798 B14592.138;44050 B14592.163;44106 B14592.139;31687 B14592.177;32502 B14592.142;44840 B14592.165;44874 B14592.143;38422 B14592.178;38698 B14592.146;44966 B14592.167;45020 B14592.147;38422 B14592.179;38698 B14592.150;44966 B14592.169;45020 B14592.151;44066 B14592.180;44130 B14592.154;45065 B14592.171;45089 B14592.155"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-15179) 8388608, degreeTerms% "12445 1;12447 -1;24313 -1;25278 -1;31650 -1;32466 -1;32580 -2;34842 -2;38395 -2;38661 -2;43776 -1;43798 -1;44050 -1;44106 -1;31687 -1;32502 -1;44840 -1;44874 -1;38422 -2;38698 -2;44966 -2;45020 -2;44066 -1;44130 -1;45065 -1;45089 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def row10 : WeightedRow := ⟨mkRat (-15179) 8388608, degreeTerms% "12445 1;12447 -1;24313 -1;25278 -1;31650 -1;32466 -1;32580 -2;34842 -2;38395 -2;38661 -2;43776 -1;43798 -1;44050 -1;44106 -1;31687 -1;32502 -1;44840 -1;44874 -1;38422 -2;38698 -2;44966 -2;45020 -2;44066 -1;44130 -1;45065 -1;45089 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12445 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-432125) 67108864, degreeTerms% "12445 1;12446 -1;23237 -1;23601 -1;43818 -1;44795 -1;31687 -3;32502 -3;44840 -3;44874 -3;38422 -3;38698 -3;44966 -3;45020 -3;44066 -1;44130 -1;45065 -1;45089 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12446 B14592.123;23237 B14592.181;23601 B14592.140;43818 B14592.164;44795 B14592.141;31687 B14592.177;32502 B14592.142;44840 B14592.165;44874 B14592.143;31687 B14592.182;32502 B14592.144;44840 B14592.166;44874 B14592.145;38422 B14592.178;38698 B14592.146;44966 B14592.167;45020 B14592.147;31687 B14592.183;32502 B14592.148;44840 B14592.168;44874 B14592.149;38422 B14592.179;38698 B14592.150;44966 B14592.169;45020 B14592.151;38422 B14592.184;38698 B14592.152;44966 B14592.170;45020 B14592.153;44066 B14592.180;44130 B14592.154;45065 B14592.171;45089 B14592.155"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12450 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-531791) 33554432, degreeTerms% "12450 1;12455 -1;21734 -1;23591 -1;25271 -1;32467 -1;25279 -2;32468 -2;34836 -2;38662 -2;34844 -1;38664 -1;43799 -1;44108 -1;23597 -1;44797 -1;32479 -1;44868 -1;32488 -2;44875 -2;38675 -2;45021 -2;38692 -1;45022 -1;44123 -1;45090 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12455 B14592.123;21734 B14592.124;23591 B14592.125;25271 B14592.126;32467 B14592.127;25279 B14592.128;32468 B14592.129;34836 B14592.130;38662 B14592.131;25279 B14592.132;32468 B14592.133;34836 B14592.134;38662 B14592.135;34844 B14592.136;38664 B14592.137;43799 B14592.138;44108 B14592.139;23597 B14592.140;44797 B14592.141;32479 B14592.142;44868 B14592.185;32488 B14592.144;44875 B14592.186;38675 B14592.146;45021 B14592.147;32488 B14592.148;44875 B14592.187;38675 B14592.150;45021 B14592.151;38692 B14592.152;45022 B14592.153;44123 B14592.154;45090 B14592.155"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12450 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-273341) 16777216, degreeTerms% "12450 1;12454 -1;23220 -1;23591 -1;31653 -1;32467 -1;31654 -2;32468 -2;38396 -2;38662 -2;38397 -1;38664 -1;44051 -1;44108 -1;43822 -1;44797 -1;44825 -1;44868 -1;44832 -2;44875 -2;44967 -2;45021 -2;44968 -1;45022 -1;45066 -1;45090 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12454 B14592.123;23220 B14592.156;23591 B14592.125;31653 B14592.157;32467 B14592.127;31654 B14592.158;32468 B14592.129;38396 B14592.159;38662 B14592.131;31654 B14592.160;32468 B14592.133;38396 B14592.161;38662 B14592.135;38397 B14592.162;38664 B14592.137;44051 B14592.163;44108 B14592.139;43822 B14592.164;44797 B14592.141;44825 B14592.165;44868 B14592.185;44832 B14592.166;44875 B14592.186;44967 B14592.167;45021 B14592.147;44832 B14592.168;44875 B14592.187;44967 B14592.169;45021 B14592.151;44968 B14592.170;45022 B14592.153;45066 B14592.171;45090 B14592.155"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12450 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-296509) 67108864, degreeTerms% "12450 1;12453 -1;24296 -1;25271 -1;31653 -1;32467 -1;32565 -2;34836 -2;38396 -2;38662 -2;43777 -1;43799 -1;44051 -1;44108 -1;31676 -1;32479 -1;44825 -1;44868 -1;38407 -2;38675 -2;44967 -2;45021 -2;44059 -1;44123 -1;45066 -1;45090 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12453 B14592.123;24296 B14592.173;25271 B14592.126;31653 B14592.157;32467 B14592.127;32565 B14592.174;34836 B14592.130;38396 B14592.159;38662 B14592.131;32565 B14592.175;34836 B14592.134;38396 B14592.161;38662 B14592.135;43777 B14592.176;43799 B14592.138;44051 B14592.163;44108 B14592.139;31676 B14592.177;32479 B14592.142;44825 B14592.165;44868 B14592.185;38407 B14592.178;38675 B14592.146;44967 B14592.167;45021 B14592.147;38407 B14592.179;38675 B14592.150;44967 B14592.169;45021 B14592.151;44059 B14592.180;44123 B14592.154;45066 B14592.171;45090 B14592.155"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5919, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v12450 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-160555) 67108864, degreeTerms% "12450 1;12452 -1;24314 -1;25279 -1;31654 -1;32468 -1;32565 -1;34836 -1;38396 -1;38662 -1;32582 -1;34844 -1;38397 -1;38664 -1;43777 -1;43799 -1;44051 -1;44108 -1;31682 -1;32488 -1;44832 -1;44875 -1;38407 -1;38675 -1;44967 -1;45021 -1;38416 -1;38692 -1;44968 -1;45022 -1;44059 -1;44123 -1;45066 -1;45090 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "12452 B14592.188;24314 B14592.189;25279 B14592.128;31654 B14592.158;32468 B14592.129;32565 B14592.174;34836 B14592.130;38396 B14592.159;38662 B14592.131;32582 B14592.190;34844 B14592.136;38397 B14592.162;38664 B14592.137;43777 B14592.176;43799 B14592.138;44051 B14592.163;44108 B14592.139;31682 B14592.182;32488 B14592.144;44832 B14592.166;44875 B14592.186;38407 B14592.178;38675 B14592.146;44967 B14592.167;45021 B14592.147;38416 B14592.184;38692 B14592.152;44968 B14592.170;45022 B14592.153;44059 B14592.180;44123 B14592.154;45066 B14592.171;45090 B14592.155"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05919.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14704
end
