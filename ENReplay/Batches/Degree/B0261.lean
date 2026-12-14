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
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskMoves.Rows16704
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P026
public import ENReplay.Keys.P041
public import ENReplay.Keys.P043
public import ENReplay.Keys.P050
public import ENReplay.Keys.P054
public import ENReplay.Keys.P058
public import ENReplay.Keys.P061
public import ENReplay.Keys.P065
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069
public import ENReplay.Keys.P070
public import ENReplay.Keys.P073
public import ENReplay.Keys.P074
public import ENReplay.Keys.P076
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655
public import ENReplay.Keys.P051
public import ENReplay.Keys.P071

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows16704

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14491 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-965423) 67108864, degreeTerms% "14491 1;14494 -1;30456 -1;32900 -1;32936 -1;35580 -1;37545 -2;41355 -2;41384 -2;41833 -2;42922 -1;45884 -1;45925 -1;46090 -1;40346 -1;44976 -1;44998 -1;45073 -1;42940 -2;45905 -2;45932 -2;46112 -2;43543 -1;47252 -1;47263 -1;47284 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14494 B16704.0;30456 B16704.1;32900 B16704.2;32936 B16704.3;35580 B16704.4;37545 B16704.5;41355 B16704.6;41384 B16704.7;41833 B16704.8;37545 B16704.9;41355 B16704.10;41384 B16704.11;41833 B16704.12;42922 B16704.13;45884 B16704.14;45925 B16704.15;46090 B16704.16;40346 B16704.17;44976 B16704.18;44998 B16704.19;45073 B16704.20;42940 B16704.21;45905 B16704.22;45932 B16704.23;46112 B16704.24;42940 B16704.25;45905 B16704.26;45932 B16704.27;46112 B16704.28;43543 B16704.29;47252 B16704.30;47263 B16704.31;47284 B16704.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14491 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-170305) 16777216, degreeTerms% "14491 1;14493 -1;30474 -1;32910 -1;32951 -1;35588 -1;37545 -1;41355 -1;41384 -1;41833 -1;40361 -1;44966 -1;44992 -1;45065 -1;42922 -1;45884 -1;45925 -1;46090 -1;37567 -1;41374 -1;41392 -1;41853 -1;42940 -1;45905 -1;45932 -1;46112 -1;42951 -1;45917 -1;45940 -1;46123 -1;43543 -1;47252 -1;47263 -1;47284 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14493 B16704.33;30474 B16704.34;32910 B16704.35;32951 B16704.36;35588 B16704.37;37545 B16704.5;41355 B16704.6;41384 B16704.7;41833 B16704.8;40361 B16704.38;44966 B16704.39;44992 B16704.40;45065 B16704.41;42922 B16704.13;45884 B16704.14;45925 B16704.15;46090 B16704.16;37567 B16704.42;41374 B16704.43;41392 B16704.44;41853 B16704.45;42940 B16704.21;45905 B16704.22;45932 B16704.23;46112 B16704.24;42951 B16704.46;45917 B16704.47;45940 B16704.48;46123 B16704.49;43543 B16704.29;47252 B16704.30;47263 B16704.31;47284 B16704.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-170305) 16777216, degreeTerms% "14491 1;14493 -1;30474 -1;32910 -1;32951 -1;35588 -1;37545 -1;41355 -1;41384 -1;41833 -1;40361 -1;44966 -1;44992 -1;45065 -1;42922 -1;45884 -1;45925 -1;46090 -1;37567 -1;41374 -1;41392 -1;41853 -1;42940 -1;45905 -1;45932 -1;46112 -1;42951 -1;45917 -1;45940 -1;46123 -1;43543 -1;47252 -1;47263 -1;47284 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14491 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1746271) 67108864, degreeTerms% "14491 1;14492 -1;30481 -1;32921 -1;32955 -1;35596 -1;40346 -1;44976 -1;44998 -1;45073 -1;37567 -2;41374 -2;41392 -2;41853 -2;42940 -2;45905 -2;45932 -2;46112 -2;42951 -1;45917 -1;45940 -1;46123 -1;43543 -1;47252 -1;47263 -1;47284 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14492 B16704.0;30481 B16704.50;32921 B16704.51;32955 B16704.52;35596 B16704.53;40346 B16704.17;44976 B16704.18;44998 B16704.19;45073 B16704.20;37567 B16704.42;41374 B16704.43;41392 B16704.44;41853 B16704.45;42940 B16704.21;45905 B16704.22;45932 B16704.23;46112 B16704.24;37567 B16704.54;41374 B16704.55;41392 B16704.56;41853 B16704.57;42940 B16704.25;45905 B16704.26;45932 B16704.27;46112 B16704.28;42951 B16704.46;45917 B16704.47;45940 B16704.48;46123 B16704.49;43543 B16704.29;47252 B16704.30;47263 B16704.31;47284 B16704.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14497 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2603669) 67108864, degreeTerms% "14497 1;14501 -1;24413 -1;25587 -1;32901 -2;35581 -2;41356 -1;41834 -1;32912 -2;35590 -2;41358 -2;41836 -2;44967 -2;45066 -2;45886 -2;46092 -2;41375 -1;41854 -1;45907 -2;46114 -2;47253 -1;47285 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14501 B16704.0;24413 B16704.58;25587 B16704.59;32901 B16704.2;35581 B16704.4;32901 B16704.35;35581 B16704.37;41356 B16704.6;41834 B16704.8;32912 B16704.60;35590 B16704.61;41358 B16704.10;41836 B16704.12;44967 B16704.39;45066 B16704.41;45886 B16704.14;46092 B16704.16;32912 B16704.51;35590 B16704.53;44967 B16704.18;45066 B16704.20;41358 B16704.43;41836 B16704.45;45886 B16704.22;46092 B16704.24;41375 B16704.55;41854 B16704.57;45907 B16704.26;46114 B16704.28;45907 B16704.47;46114 B16704.49;47253 B16704.30;47285 B16704.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14497 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-848863) 67108864, degreeTerms% "14497 1;14500 -1;24425 -1;25587 -1;32939 -2;35581 -2;41385 -1;41834 -1;32953 -2;35590 -2;41386 -2;41836 -2;44993 -2;45066 -2;45926 -2;46092 -2;41393 -1;41854 -1;45934 -2;46114 -2;47264 -1;47285 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14500 B16704.0;24425 B16704.62;25587 B16704.59;32939 B16704.3;35581 B16704.4;32939 B16704.36;35581 B16704.37;41385 B16704.7;41834 B16704.8;32953 B16704.63;35590 B16704.61;41386 B16704.11;41836 B16704.12;44993 B16704.40;45066 B16704.41;45926 B16704.15;46092 B16704.16;32953 B16704.52;35590 B16704.53;44993 B16704.19;45066 B16704.20;41386 B16704.44;41836 B16704.45;45926 B16704.23;46092 B16704.24;41393 B16704.56;41854 B16704.57;45934 B16704.27;46114 B16704.28;45934 B16704.48;46114 B16704.49;47264 B16704.31;47285 B16704.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14497 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-449197) 67108864, degreeTerms% "14497 1;14499 -1;30460 -1;32901 -1;32939 -1;35581 -1;37549 -1;41356 -1;41385 -1;41834 -1;37553 -1;41358 -1;41386 -1;41836 -1;42926 -2;45886 -2;45926 -2;46092 -2;40353 -1;44967 -1;44993 -1;45066 -1;42946 -1;45907 -1;45934 -1;46114 -1;43545 -1;47253 -1;47264 -1;47285 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14499 B16704.64;30460 B16704.1;32901 B16704.2;32939 B16704.3;35581 B16704.4;37549 B16704.5;41356 B16704.6;41385 B16704.7;41834 B16704.8;37553 B16704.9;41358 B16704.10;41386 B16704.11;41836 B16704.12;42926 B16704.13;45886 B16704.14;45926 B16704.15;46092 B16704.16;40353 B16704.17;44967 B16704.18;44993 B16704.19;45066 B16704.20;42926 B16704.21;45886 B16704.22;45926 B16704.23;46092 B16704.24;42946 B16704.25;45907 B16704.26;45934 B16704.27;46114 B16704.28;43545 B16704.29;47253 B16704.30;47264 B16704.31;47285 B16704.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14497 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-449197) 67108864, degreeTerms% "14497 1;14499 -1;30460 -1;32901 -1;32939 -1;35581 -1;37549 -1;41356 -1;41385 -1;41834 -1;40353 -1;44967 -1;44993 -1;45066 -1;42926 -2;45886 -2;45926 -2;46092 -2;37553 -1;41358 -1;41386 -1;41836 -1;42946 -1;45907 -1;45934 -1;46114 -1;43545 -1;47253 -1;47264 -1;47285 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14499 B16704.64;30460 B16704.1;32901 B16704.2;32939 B16704.3;35581 B16704.4;37549 B16704.5;41356 B16704.6;41385 B16704.7;41834 B16704.8;37553 B16704.9;41358 B16704.10;41386 B16704.11;41836 B16704.12;42926 B16704.13;45886 B16704.14;45926 B16704.15;46092 B16704.16;40353 B16704.17;44967 B16704.18;44993 B16704.19;45066 B16704.20;42926 B16704.21;45886 B16704.22;45926 B16704.23;46092 B16704.24;42946 B16704.25;45907 B16704.26;45934 B16704.27;46114 B16704.28;43545 B16704.29;47253 B16704.30;47264 B16704.31;47285 B16704.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14497 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-929217) 67108864, degreeTerms% "14497 1;14498 -1;30476 -1;32912 -1;32953 -1;35590 -1;37553 -1;41358 -1;41386 -1;41836 -1;40353 -1;44967 -1;44993 -1;45066 -1;42926 -1;45886 -1;45926 -1;46092 -1;37568 -1;41375 -1;41393 -1;41854 -1;42946 -2;45907 -2;45934 -2;46114 -2;43545 -1;47253 -1;47264 -1;47285 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14498 B16704.64;30476 B16704.65;32912 B16704.60;32953 B16704.63;35590 B16704.61;37553 B16704.9;41358 B16704.10;41386 B16704.11;41836 B16704.12;40353 B16704.38;44967 B16704.39;44993 B16704.40;45066 B16704.41;42926 B16704.13;45886 B16704.14;45926 B16704.15;46092 B16704.16;37568 B16704.54;41375 B16704.55;41393 B16704.56;41854 B16704.57;42946 B16704.25;45907 B16704.26;45934 B16704.27;46114 B16704.28;42946 B16704.46;45907 B16704.47;45934 B16704.48;46114 B16704.49;43545 B16704.29;47253 B16704.30;47264 B16704.31;47285 B16704.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14497 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-929217) 67108864, degreeTerms% "14497 1;14498 -1;30476 -1;32912 -1;32953 -1;35590 -1;40353 -1;44967 -1;44993 -1;45066 -1;37553 -1;41358 -1;41386 -1;41836 -1;42926 -1;45886 -1;45926 -1;46092 -1;37568 -1;41375 -1;41393 -1;41854 -1;42946 -2;45907 -2;45934 -2;46114 -2;43545 -1;47253 -1;47264 -1;47285 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14498 B16704.64;30476 B16704.65;32912 B16704.60;32953 B16704.63;35590 B16704.61;37553 B16704.9;41358 B16704.10;41386 B16704.11;41836 B16704.12;40353 B16704.38;44967 B16704.39;44993 B16704.40;45066 B16704.41;42926 B16704.13;45886 B16704.14;45926 B16704.15;46092 B16704.16;37568 B16704.54;41375 B16704.55;41393 B16704.56;41854 B16704.57;42946 B16704.25;45907 B16704.26;45934 B16704.27;46114 B16704.28;42946 B16704.46;45907 B16704.47;45934 B16704.48;46114 B16704.49;43545 B16704.29;47253 B16704.30;47264 B16704.31;47285 B16704.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14502 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-457937) 33554432, degreeTerms% "14502 1;14506 -1;24414 -1;25588 -1;32902 -2;35582 -2;32911 -2;35589 -2;41359 -4;41837 -4;44969 -1;45067 -1;45887 -2;46093 -2;44977 -1;45074 -1;45906 -2;46113 -2;47254 -1;47286 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14506 B16704.0;24414 B16704.58;25588 B16704.59;32902 B16704.2;35582 B16704.4;32911 B16704.35;35589 B16704.37;41359 B16704.6;41837 B16704.8;32911 B16704.60;35589 B16704.61;41359 B16704.10;41837 B16704.12;44969 B16704.39;45067 B16704.41;45887 B16704.14;46093 B16704.16;32902 B16704.51;35582 B16704.53;44977 B16704.18;45074 B16704.20;41359 B16704.66;41837 B16704.67;45906 B16704.22;46113 B16704.24;41359 B16704.68;41837 B16704.69;45906 B16704.26;46113 B16704.28;45887 B16704.47;46093 B16704.49;47254 B16704.30;47286 B16704.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14502 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-43329) 16777216, degreeTerms% "14502 1;14505 -1;24426 -1;25588 -1;32940 -2;35582 -2;32952 -2;35589 -2;41387 -4;41837 -4;44994 -1;45067 -1;45927 -2;46093 -2;44999 -1;45074 -1;45933 -2;46113 -2;47265 -1;47286 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14505 B16704.0;24426 B16704.62;25588 B16704.59;32940 B16704.3;35582 B16704.4;32952 B16704.36;35589 B16704.37;41387 B16704.7;41837 B16704.8;32952 B16704.63;35589 B16704.61;41387 B16704.11;41837 B16704.12;44994 B16704.40;45067 B16704.41;45927 B16704.15;46093 B16704.16;32940 B16704.52;35582 B16704.53;44999 B16704.19;45074 B16704.20;41387 B16704.70;41837 B16704.67;45933 B16704.23;46113 B16704.24;41387 B16704.71;41837 B16704.69;45933 B16704.27;46113 B16704.28;45927 B16704.48;46093 B16704.49;47265 B16704.31;47286 B16704.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14502 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-558289) 67108864, degreeTerms% "14502 1;14503 -1;30461 -1;32902 -1;32940 -1;35582 -1;37554 -2;41359 -2;41387 -2;41837 -2;42929 -1;45887 -1;45927 -1;46093 -1;40349 -1;44977 -1;44999 -1;45074 -1;42943 -2;45906 -2;45933 -2;46113 -2;43547 -1;47254 -1;47265 -1;47286 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14503 B16704.72;30461 B16704.1;32902 B16704.2;32940 B16704.3;35582 B16704.4;37554 B16704.5;41359 B16704.6;41387 B16704.7;41837 B16704.8;37554 B16704.9;41359 B16704.10;41387 B16704.11;41837 B16704.12;42929 B16704.13;45887 B16704.14;45927 B16704.15;46093 B16704.16;40349 B16704.17;44977 B16704.18;44999 B16704.19;45074 B16704.20;42943 B16704.21;45906 B16704.22;45933 B16704.23;46113 B16704.24;42943 B16704.25;45906 B16704.26;45933 B16704.27;46113 B16704.28;43547 B16704.29;47254 B16704.30;47265 B16704.31;47286 B16704.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14502 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-182051) 33554432, degreeTerms% "14502 1;14504 -1;30475 -1;32911 -1;32952 -1;35589 -1;37554 -2;41359 -2;41387 -2;41837 -2;40363 -1;44969 -1;44994 -1;45067 -1;42929 -2;45887 -2;45927 -2;46093 -2;42943 -1;45906 -1;45933 -1;46113 -1;43547 -1;47254 -1;47265 -1;47286 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14504 B16704.33;30475 B16704.34;32911 B16704.35;32952 B16704.36;35589 B16704.37;37554 B16704.5;41359 B16704.6;41387 B16704.7;41837 B16704.8;40363 B16704.38;44969 B16704.39;44994 B16704.40;45067 B16704.41;42929 B16704.13;45887 B16704.14;45927 B16704.15;46093 B16704.16;37554 B16704.73;41359 B16704.66;41387 B16704.70;41837 B16704.67;42943 B16704.21;45906 B16704.22;45933 B16704.23;46113 B16704.24;42929 B16704.46;45887 B16704.47;45927 B16704.48;46093 B16704.49;43547 B16704.29;47254 B16704.30;47265 B16704.31;47286 B16704.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-182051) 33554432, degreeTerms% "14502 1;14504 -1;30475 -1;32911 -1;32952 -1;35589 -1;37554 -2;41359 -2;41387 -2;41837 -2;40363 -1;44969 -1;44994 -1;45067 -1;42929 -2;45887 -2;45927 -2;46093 -2;42943 -1;45906 -1;45933 -1;46113 -1;43547 -1;47254 -1;47265 -1;47286 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14502 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-558289) 67108864, degreeTerms% "14502 1;14503 -1;30461 -1;32902 -1;32940 -1;35582 -1;40349 -1;44977 -1;44999 -1;45074 -1;37554 -2;41359 -2;41387 -2;41837 -2;42943 -2;45906 -2;45933 -2;46113 -2;42929 -1;45887 -1;45927 -1;46093 -1;43547 -1;47254 -1;47265 -1;47286 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14503 B16704.72;30461 B16704.1;32902 B16704.2;32940 B16704.3;35582 B16704.4;37554 B16704.5;41359 B16704.6;41387 B16704.7;41837 B16704.8;37554 B16704.9;41359 B16704.10;41387 B16704.11;41837 B16704.12;42929 B16704.13;45887 B16704.14;45927 B16704.15;46093 B16704.16;40349 B16704.17;44977 B16704.18;44999 B16704.19;45074 B16704.20;42943 B16704.21;45906 B16704.22;45933 B16704.23;46113 B16704.24;42943 B16704.25;45906 B16704.26;45933 B16704.27;46113 B16704.28;43547 B16704.29;47254 B16704.30;47265 B16704.31;47286 B16704.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16704
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16720

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14507 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-630353) 67108864, degreeTerms% "14507 1;14511 -1;24416 -1;25590 -1;32904 -1;35583 -1;32917 -2;35591 -2;41360 -2;41838 -2;44970 -1;45068 -1;45888 -1;46094 -1;32927 -1;35598 -1;44980 -1;45075 -1;41378 -2;41855 -2;45909 -2;46115 -2;45920 -1;46124 -1;47258 -1;47287 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14511 B16704.74;24416 B16704.58;25590 B16704.59;32904 B16704.2;35583 B16704.4;32917 B16704.35;35591 B16704.37;41360 B16704.6;41838 B16704.8;32917 B16704.60;35591 B16704.61;41360 B16704.10;41838 B16704.12;44970 B16704.39;45068 B16704.41;45888 B16704.14;46094 B16704.16;32927 B16704.51;35598 B16704.53;44980 B16704.18;45075 B16704.20;41378 B16704.43;41855 B16704.45;45909 B16704.22;46115 B16704.24;41378 B16704.55;41855 B16704.57;45909 B16704.26;46115 B16704.28;45920 B16704.47;46124 B16704.49;47258 B16704.30;47287 B16704.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-630353) 67108864, degreeTerms% "14507 1;14511 -1;24416 -1;25590 -1;32904 -1;35583 -1;32917 -2;35591 -2;41360 -2;41838 -2;44970 -1;45068 -1;45888 -1;46094 -1;32927 -1;35598 -1;44980 -1;45075 -1;41378 -2;41855 -2;45909 -2;46115 -2;45920 -1;46124 -1;47258 -1;47287 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14507 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-209567) 33554432, degreeTerms% "14507 1;14510 -1;30457 -1;32904 -2;35583 -1;37546 -2;41360 -4;41838 -2;42923 -1;45888 -2;46094 -1;40347 -1;44980 -2;45075 -1;42941 -2;45909 -4;46115 -2;43544 -1;47258 -2;47287 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14510 B16704.0;30457 B16704.1;32904 B16704.2;32904 B16704.3;35583 B16704.4;37546 B16704.5;41360 B16704.6;41360 B16704.7;41838 B16704.8;37546 B16704.9;41360 B16704.10;41360 B16704.11;41838 B16704.12;42923 B16704.13;45888 B16704.14;45888 B16704.15;46094 B16704.16;40347 B16704.17;44980 B16704.18;44980 B16704.19;45075 B16704.20;42941 B16704.21;45909 B16704.22;45909 B16704.23;46115 B16704.24;42941 B16704.25;45909 B16704.26;45909 B16704.27;46115 B16704.28;43544 B16704.29;47258 B16704.30;47258 B16704.31;47287 B16704.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14507 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-14237) 67108864, degreeTerms% "14507 1;14509 -1;30477 -1;32917 -2;35591 -1;37546 -1;41360 -2;41838 -1;40362 -1;44970 -2;45068 -1;42923 -1;45888 -2;46094 -1;37569 -1;41378 -2;41855 -1;42941 -1;45909 -2;46115 -1;42952 -1;45920 -2;46124 -1;43544 -1;47258 -2;47287 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14509 B16704.33;30477 B16704.34;32917 B16704.35;32917 B16704.36;35591 B16704.37;37546 B16704.5;41360 B16704.6;41360 B16704.7;41838 B16704.8;40362 B16704.38;44970 B16704.39;44970 B16704.40;45068 B16704.41;42923 B16704.13;45888 B16704.14;45888 B16704.15;46094 B16704.16;37569 B16704.42;41378 B16704.43;41378 B16704.44;41855 B16704.45;42941 B16704.21;45909 B16704.22;45909 B16704.23;46115 B16704.24;42952 B16704.46;45920 B16704.47;45920 B16704.48;46124 B16704.49;43544 B16704.29;47258 B16704.30;47258 B16704.31;47287 B16704.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-14237) 67108864, degreeTerms% "14507 1;14509 -1;30477 -1;32917 -2;35591 -1;37546 -1;41360 -2;41838 -1;40362 -1;44970 -2;45068 -1;42923 -1;45888 -2;46094 -1;37569 -1;41378 -2;41855 -1;42941 -1;45909 -2;46115 -1;42952 -1;45920 -2;46124 -1;43544 -1;47258 -2;47287 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14507 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-320797) 33554432, degreeTerms% "14507 1;14508 -1;30482 -1;32927 -2;35598 -1;40347 -1;44980 -2;45075 -1;37569 -2;41378 -4;41855 -2;42941 -2;45909 -4;46115 -2;42952 -1;45920 -2;46124 -1;43544 -1;47258 -2;47287 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14508 B16704.0;30482 B16704.50;32927 B16704.51;32927 B16704.52;35598 B16704.53;40347 B16704.17;44980 B16704.18;44980 B16704.19;45075 B16704.20;37569 B16704.42;41378 B16704.43;41378 B16704.44;41855 B16704.45;42941 B16704.21;45909 B16704.22;45909 B16704.23;46115 B16704.24;37569 B16704.54;41378 B16704.55;41378 B16704.56;41855 B16704.57;42941 B16704.25;45909 B16704.26;45909 B16704.27;46115 B16704.28;42952 B16704.46;45920 B16704.47;45920 B16704.48;46124 B16704.49;43544 B16704.29;47258 B16704.30;47258 B16704.31;47287 B16704.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14512 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-248227) 16777216, degreeTerms% "14512 1;14515 -1;24417 -1;25591 -1;32907 -1;35584 -2;32914 -1;41361 -1;41839 -1;32919 -1;35593 -2;41362 -1;41841 -2;44971 -1;45069 -2;45889 -1;46096 -2;32926 -1;44979 -1;41376 -1;45908 -1;41379 -1;41856 -1;45911 -1;46117 -2;45919 -1;47259 -1;47288 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14515 B16704.75;24417 B16704.58;25591 B16704.59;32907 B16704.2;35584 B16704.4;32914 B16704.35;35584 B16704.76;41361 B16704.6;41839 B16704.8;32919 B16704.60;35593 B16704.61;41362 B16704.10;41841 B16704.12;44971 B16704.39;45069 B16704.41;45889 B16704.14;46096 B16704.16;32926 B16704.51;35593 B16704.77;44979 B16704.18;45069 B16704.78;41376 B16704.43;41841 B16704.79;45908 B16704.22;46096 B16704.80;41379 B16704.55;41856 B16704.57;45911 B16704.26;46117 B16704.28;45919 B16704.47;46117 B16704.81;47259 B16704.30;47288 B16704.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14512 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-248227) 16777216, degreeTerms% "14512 1;14515 -1;24417 -1;25591 -1;32914 -1;35584 -2;32907 -1;41361 -1;41839 -1;32926 -1;35593 -2;41376 -1;41841 -2;44979 -1;45069 -2;45908 -1;46096 -2;32919 -1;44971 -1;41362 -1;45889 -1;41379 -1;41856 -1;45919 -1;46117 -2;45911 -1;47259 -1;47288 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14515 B16704.75;24417 B16704.58;25591 B16704.59;32907 B16704.2;35584 B16704.4;32914 B16704.35;35584 B16704.76;41361 B16704.6;41839 B16704.8;32919 B16704.60;35593 B16704.61;41362 B16704.10;41841 B16704.12;44971 B16704.39;45069 B16704.41;45889 B16704.14;46096 B16704.16;32926 B16704.51;35593 B16704.77;44979 B16704.18;45069 B16704.78;41376 B16704.43;41841 B16704.79;45908 B16704.22;46096 B16704.80;41379 B16704.55;41856 B16704.57;45911 B16704.26;46117 B16704.28;45919 B16704.47;46117 B16704.81;47259 B16704.30;47288 B16704.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14512 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (20679) 67108864, degreeTerms% "14512 1;14514 -1;30462 -1;32907 -1;32914 -1;35584 -1;37550 -1;41361 -2;41839 -1;37555 -1;41362 -1;41376 -1;41841 -1;42927 -2;45889 -2;45908 -2;46096 -2;40354 -1;44979 -1;44971 -1;45069 -1;42947 -1;45911 -1;45919 -1;46117 -1;43546 -1;47259 -2;47288 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14514 B16704.75;30462 B16704.1;32907 B16704.2;32914 B16704.3;35584 B16704.4;37550 B16704.5;41361 B16704.6;41361 B16704.82;41839 B16704.8;37555 B16704.9;41362 B16704.10;41376 B16704.11;41841 B16704.12;42927 B16704.13;45889 B16704.14;45908 B16704.15;46096 B16704.16;40354 B16704.17;44979 B16704.18;44971 B16704.19;45069 B16704.78;42927 B16704.83;45908 B16704.22;45889 B16704.23;46096 B16704.80;42947 B16704.25;45911 B16704.26;45919 B16704.27;46117 B16704.28;43546 B16704.29;47259 B16704.30;47259 B16704.84;47288 B16704.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14512 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (20679) 67108864, degreeTerms% "14512 1;14514 -1;30462 -1;32914 -1;32907 -1;35584 -1;37550 -1;41361 -2;41839 -1;40354 -1;44971 -1;44979 -1;45069 -1;42927 -2;45889 -2;45908 -2;46096 -2;37555 -1;41376 -1;41362 -1;41841 -1;42947 -1;45919 -1;45911 -1;46117 -1;43546 -1;47259 -2;47288 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14514 B16704.75;30462 B16704.1;32907 B16704.2;32914 B16704.3;35584 B16704.4;37550 B16704.5;41361 B16704.6;41361 B16704.82;41839 B16704.8;37555 B16704.9;41362 B16704.10;41376 B16704.11;41841 B16704.12;42927 B16704.13;45889 B16704.14;45908 B16704.15;46096 B16704.16;40354 B16704.17;44979 B16704.18;44971 B16704.19;45069 B16704.78;42927 B16704.83;45908 B16704.22;45889 B16704.23;46096 B16704.80;42947 B16704.25;45911 B16704.26;45919 B16704.27;46117 B16704.28;43546 B16704.29;47259 B16704.30;47259 B16704.84;47288 B16704.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14512 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-24701) 67108864, degreeTerms% "14512 1;14513 -1;30479 -1;32919 -1;32926 -1;35593 -1;37555 -1;41362 -1;41376 -1;41841 -1;40354 -1;44971 -1;44979 -1;45069 -1;42927 -1;45889 -1;45908 -1;46096 -1;37570 -1;41379 -2;41856 -1;42947 -2;45911 -2;45919 -2;46117 -2;43546 -1;47259 -2;47288 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14513 B16704.75;30479 B16704.65;32919 B16704.60;32926 B16704.63;35593 B16704.61;37555 B16704.9;41362 B16704.10;41376 B16704.11;41841 B16704.12;40354 B16704.85;44971 B16704.39;44979 B16704.40;45069 B16704.41;42927 B16704.13;45889 B16704.14;45908 B16704.15;46096 B16704.16;37570 B16704.54;41379 B16704.55;41379 B16704.71;41856 B16704.57;42947 B16704.25;45911 B16704.26;45919 B16704.27;46117 B16704.28;42947 B16704.86;45919 B16704.47;45911 B16704.48;46117 B16704.81;43546 B16704.29;47259 B16704.30;47259 B16704.84;47288 B16704.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14512 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-24701) 67108864, degreeTerms% "14512 1;14513 -1;30479 -1;32926 -1;32919 -1;35593 -1;40354 -1;44979 -1;44971 -1;45069 -1;37555 -1;41376 -1;41362 -1;41841 -1;42927 -1;45908 -1;45889 -1;46096 -1;37570 -1;41379 -2;41856 -1;42947 -2;45911 -2;45919 -2;46117 -2;43546 -1;47259 -2;47288 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14513 B16704.75;30479 B16704.65;32919 B16704.60;32926 B16704.63;35593 B16704.61;37555 B16704.9;41362 B16704.10;41376 B16704.11;41841 B16704.12;40354 B16704.85;44971 B16704.39;44979 B16704.40;45069 B16704.41;42927 B16704.13;45889 B16704.14;45908 B16704.15;46096 B16704.16;37570 B16704.54;41379 B16704.55;41379 B16704.71;41856 B16704.57;42947 B16704.25;45911 B16704.26;45919 B16704.27;46117 B16704.28;42947 B16704.86;45919 B16704.47;45911 B16704.48;46117 B16704.81;43546 B16704.29;47259 B16704.30;47259 B16704.84;47288 B16704.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14516 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-141677) 8388608, degreeTerms% "14516 1;14519 -1;24418 -1;25592 -1;32908 -1;35585 -2;32918 -2;35592 -2;41363 -2;41842 -4;44972 -1;45070 -1;45890 -1;46097 -2;32923 -1;44981 -1;45076 -1;41377 -2;45910 -2;46116 -2;45918 -1;47260 -1;47289 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14519 B16704.87;24418 B16704.58;25592 B16704.59;32908 B16704.2;35585 B16704.4;32918 B16704.35;35592 B16704.37;41363 B16704.6;41842 B16704.8;32918 B16704.60;35592 B16704.61;41363 B16704.10;41842 B16704.12;44972 B16704.39;45070 B16704.41;45890 B16704.14;46097 B16704.16;32923 B16704.51;35585 B16704.77;44981 B16704.18;45076 B16704.20;41377 B16704.43;41842 B16704.88;45910 B16704.22;46116 B16704.24;41377 B16704.55;41842 B16704.89;45910 B16704.26;46116 B16704.28;45918 B16704.47;46097 B16704.81;47260 B16704.30;47289 B16704.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14516 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-141677) 8388608, degreeTerms% "14516 1;14519 -1;24418 -1;25592 -1;32923 -1;35585 -2;32918 -2;35592 -2;41377 -2;41842 -4;44972 -1;45070 -1;45918 -1;46097 -2;32908 -1;44981 -1;45076 -1;41363 -2;45910 -2;46116 -2;45890 -1;47260 -1;47289 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14519 B16704.87;24418 B16704.58;25592 B16704.59;32908 B16704.2;35585 B16704.4;32918 B16704.35;35592 B16704.37;41363 B16704.6;41842 B16704.8;32918 B16704.60;35592 B16704.61;41363 B16704.10;41842 B16704.12;44972 B16704.39;45070 B16704.41;45890 B16704.14;46097 B16704.16;32923 B16704.51;35585 B16704.77;44981 B16704.18;45076 B16704.20;41377 B16704.43;41842 B16704.88;45910 B16704.22;46116 B16704.24;41377 B16704.55;41842 B16704.89;45910 B16704.26;46116 B16704.28;45918 B16704.47;46097 B16704.81;47260 B16704.30;47289 B16704.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14516 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-231781) 16777216, degreeTerms% "14516 1;14517 -1;30463 -1;32908 -1;32923 -1;35585 -1;37556 -2;41363 -2;41377 -2;41842 -2;42930 -1;45890 -1;45918 -1;46097 -1;40350 -1;44981 -2;45076 -1;42944 -2;45910 -4;46116 -2;43548 -1;47260 -2;47289 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14517 B16704.87;30463 B16704.1;32908 B16704.2;32923 B16704.3;35585 B16704.4;37556 B16704.5;41363 B16704.6;41377 B16704.82;41842 B16704.8;37556 B16704.9;41363 B16704.10;41377 B16704.90;41842 B16704.12;42930 B16704.13;45890 B16704.14;45918 B16704.15;46097 B16704.16;40350 B16704.17;44981 B16704.18;44981 B16704.91;45076 B16704.20;42944 B16704.21;45910 B16704.22;45910 B16704.92;46116 B16704.24;42944 B16704.25;45910 B16704.26;45910 B16704.93;46116 B16704.28;43548 B16704.29;47260 B16704.30;47260 B16704.94;47289 B16704.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14516 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-578485) 33554432, degreeTerms% "14516 1;14518 -1;30478 -1;32918 -2;35592 -1;37556 -2;41363 -2;41377 -2;41842 -2;40364 -1;44972 -2;45070 -1;42930 -2;45890 -2;45918 -2;46097 -2;42944 -1;45910 -2;46116 -1;43548 -1;47260 -2;47289 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14518 B16704.33;30478 B16704.34;32918 B16704.35;32918 B16704.95;35592 B16704.37;37556 B16704.5;41363 B16704.6;41377 B16704.82;41842 B16704.8;40364 B16704.38;44972 B16704.39;44972 B16704.96;45070 B16704.41;42930 B16704.13;45890 B16704.14;45918 B16704.15;46097 B16704.16;37556 B16704.97;41377 B16704.43;41363 B16704.70;41842 B16704.88;42944 B16704.21;45910 B16704.22;45910 B16704.92;46116 B16704.24;42930 B16704.86;45918 B16704.47;45890 B16704.48;46097 B16704.81;43548 B16704.29;47260 B16704.30;47260 B16704.94;47289 B16704.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16720
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16736

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14516 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-578485) 33554432, degreeTerms% "14516 1;14518 -1;30478 -1;32918 -2;35592 -1;37556 -2;41363 -2;41377 -2;41842 -2;40364 -1;44972 -2;45070 -1;42930 -2;45890 -2;45918 -2;46097 -2;42944 -1;45910 -2;46116 -1;43548 -1;47260 -2;47289 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14518 B16704.33;30478 B16704.34;32918 B16704.35;32918 B16704.95;35592 B16704.37;37556 B16704.5;41363 B16704.6;41377 B16704.82;41842 B16704.8;40364 B16704.38;44972 B16704.39;44972 B16704.96;45070 B16704.41;42930 B16704.13;45890 B16704.14;45918 B16704.15;46097 B16704.16;37556 B16704.97;41377 B16704.43;41363 B16704.70;41842 B16704.88;42944 B16704.21;45910 B16704.22;45910 B16704.92;46116 B16704.24;42930 B16704.86;45918 B16704.47;45890 B16704.48;46097 B16704.81;43548 B16704.29;47260 B16704.30;47260 B16704.94;47289 B16704.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14516 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-231781) 16777216, degreeTerms% "14516 1;14517 -1;30463 -1;32923 -1;32908 -1;35585 -1;40350 -1;44981 -2;45076 -1;37556 -2;41377 -2;41363 -2;41842 -2;42944 -2;45910 -4;46116 -2;42930 -1;45918 -1;45890 -1;46097 -1;43548 -1;47260 -2;47289 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14517 B16704.87;30463 B16704.1;32908 B16704.2;32923 B16704.3;35585 B16704.4;37556 B16704.5;41363 B16704.6;41377 B16704.82;41842 B16704.8;37556 B16704.9;41363 B16704.10;41377 B16704.90;41842 B16704.12;42930 B16704.13;45890 B16704.14;45918 B16704.15;46097 B16704.16;40350 B16704.17;44981 B16704.18;44981 B16704.91;45076 B16704.20;42944 B16704.21;45910 B16704.22;45910 B16704.92;46116 B16704.24;42944 B16704.25;45910 B16704.26;45910 B16704.93;46116 B16704.28;43548 B16704.29;47260 B16704.30;47260 B16704.94;47289 B16704.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14520 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-919907) 67108864, degreeTerms% "14520 1;14525 -1;24419 -1;25594 -1;32905 -1;35586 -1;32920 -2;35595 -2;41365 -2;41844 -2;44973 -1;45071 -1;45892 -1;46099 -1;32924 -1;35600 -1;44983 -1;45078 -1;41383 -2;41860 -2;45916 -2;46122 -2;45922 -1;46126 -1;47261 -1;47290 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14525 B16704.0;24419 B16704.58;25594 B16704.59;32905 B16704.2;35586 B16704.4;32920 B16704.35;35595 B16704.37;41365 B16704.6;41844 B16704.8;32920 B16704.60;35595 B16704.61;41365 B16704.10;41844 B16704.12;44973 B16704.39;45071 B16704.41;45892 B16704.14;46099 B16704.16;32924 B16704.51;35600 B16704.53;44983 B16704.18;45078 B16704.20;41383 B16704.43;41860 B16704.45;45916 B16704.22;46122 B16704.24;41383 B16704.55;41860 B16704.57;45916 B16704.26;46122 B16704.28;45922 B16704.47;46126 B16704.49;47261 B16704.30;47290 B16704.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14520 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-750963) 67108864, degreeTerms% "14520 1;14524 -1;24427 -1;25594 -1;32937 -1;35586 -1;32954 -2;35595 -2;41389 -2;41844 -2;44995 -1;45071 -1;45929 -1;46099 -1;32945 -1;35600 -1;45001 -1;45078 -1;41397 -2;41860 -2;45939 -2;46122 -2;45942 -1;46126 -1;47266 -1;47290 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14524 B16704.0;24427 B16704.62;25594 B16704.59;32937 B16704.3;35586 B16704.4;32954 B16704.36;35595 B16704.37;41389 B16704.7;41844 B16704.8;32954 B16704.63;35595 B16704.61;41389 B16704.11;41844 B16704.12;44995 B16704.40;45071 B16704.41;45929 B16704.15;46099 B16704.16;32945 B16704.52;35600 B16704.53;45001 B16704.19;45078 B16704.20;41397 B16704.44;41860 B16704.45;45939 B16704.23;46122 B16704.24;41397 B16704.56;41860 B16704.57;45939 B16704.27;46122 B16704.28;45942 B16704.48;46126 B16704.49;47266 B16704.31;47290 B16704.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14520 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-595021) 67108864, degreeTerms% "14520 1;14523 -1;30458 -1;32905 -1;32937 -1;35586 -1;37547 -2;41365 -2;41389 -2;41844 -2;42916 -1;45892 -1;45929 -1;46099 -1;40342 -1;44983 -1;45001 -1;45078 -1;42937 -2;45916 -2;45939 -2;46122 -2;43540 -1;47261 -1;47266 -1;47290 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14523 B16704.0;30458 B16704.1;32905 B16704.2;32937 B16704.3;35586 B16704.4;37547 B16704.5;41365 B16704.6;41389 B16704.7;41844 B16704.8;37547 B16704.9;41365 B16704.10;41389 B16704.11;41844 B16704.12;42916 B16704.13;45892 B16704.14;45929 B16704.15;46099 B16704.16;40342 B16704.17;44983 B16704.18;45001 B16704.19;45078 B16704.20;42937 B16704.21;45916 B16704.22;45939 B16704.23;46122 B16704.24;42937 B16704.25;45916 B16704.26;45939 B16704.27;46122 B16704.28;43540 B16704.29;47261 B16704.30;47266 B16704.31;47290 B16704.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14520 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-960065) 67108864, degreeTerms% "14520 1;14522 -1;30480 -1;32920 -1;32954 -1;35595 -1;37547 -1;41365 -1;41389 -1;41844 -1;40360 -1;44973 -1;44995 -1;45071 -1;42916 -1;45892 -1;45929 -1;46099 -1;37562 -1;41383 -1;41397 -1;41860 -1;42937 -1;45916 -1;45939 -1;46122 -1;42921 -1;45922 -1;45942 -1;46126 -1;43540 -1;47261 -1;47266 -1;47290 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14522 B16704.33;30480 B16704.34;32920 B16704.35;32954 B16704.36;35595 B16704.37;37547 B16704.5;41365 B16704.6;41389 B16704.7;41844 B16704.8;40360 B16704.38;44973 B16704.39;44995 B16704.40;45071 B16704.41;42916 B16704.13;45892 B16704.14;45929 B16704.15;46099 B16704.16;37562 B16704.73;41383 B16704.43;41397 B16704.44;41860 B16704.45;42937 B16704.21;45916 B16704.22;45939 B16704.23;46122 B16704.24;42921 B16704.46;45922 B16704.47;45942 B16704.48;46126 B16704.49;43540 B16704.29;47261 B16704.30;47266 B16704.31;47290 B16704.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-960065) 67108864, degreeTerms% "14520 1;14522 -1;30480 -1;32920 -1;32954 -1;35595 -1;37547 -1;41365 -1;41389 -1;41844 -1;40360 -1;44973 -1;44995 -1;45071 -1;42916 -1;45892 -1;45929 -1;46099 -1;37562 -1;41383 -1;41397 -1;41860 -1;42937 -1;45916 -1;45939 -1;46122 -1;42921 -1;45922 -1;45942 -1;46126 -1;43540 -1;47261 -1;47266 -1;47290 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14520 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-42889) 4194304, degreeTerms% "14520 1;14521 -1;30468 -1;32924 -1;32945 -1;35600 -1;40342 -1;44983 -1;45001 -1;45078 -1;37562 -2;41383 -2;41397 -2;41860 -2;42937 -2;45916 -2;45939 -2;46122 -2;42921 -1;45922 -1;45942 -1;46126 -1;43540 -1;47261 -1;47266 -1;47290 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14521 B16704.0;30468 B16704.50;32924 B16704.51;32945 B16704.52;35600 B16704.53;40342 B16704.17;44983 B16704.18;45001 B16704.19;45078 B16704.20;37562 B16704.73;41383 B16704.43;41397 B16704.44;41860 B16704.45;42937 B16704.21;45916 B16704.22;45939 B16704.23;46122 B16704.24;37562 B16704.98;41383 B16704.55;41397 B16704.56;41860 B16704.57;42937 B16704.25;45916 B16704.26;45939 B16704.27;46122 B16704.28;42921 B16704.46;45922 B16704.47;45942 B16704.48;46126 B16704.49;43540 B16704.29;47261 B16704.30;47266 B16704.31;47290 B16704.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14526 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-157621) 16777216, degreeTerms% "14526 1;14531 -1;24420 -1;25595 -1;32909 -1;35587 -1;32915 -2;35594 -2;41367 -2;41846 -2;44974 -1;45072 -1;45894 -1;46101 -1;32928 -1;35602 -1;44982 -1;45077 -1;41381 -2;41858 -2;45913 -2;46119 -2;45924 -1;46128 -1;47262 -1;47291 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14531 B16704.0;24420 B16704.58;25595 B16704.59;32909 B16704.2;35587 B16704.4;32915 B16704.35;35594 B16704.37;41367 B16704.6;41846 B16704.8;32915 B16704.60;35594 B16704.61;41367 B16704.10;41846 B16704.12;44974 B16704.39;45072 B16704.41;45894 B16704.14;46101 B16704.16;32928 B16704.51;35602 B16704.53;44982 B16704.18;45077 B16704.20;41381 B16704.43;41858 B16704.45;45913 B16704.22;46119 B16704.24;41381 B16704.55;41858 B16704.57;45913 B16704.26;46119 B16704.28;45924 B16704.47;46128 B16704.49;47262 B16704.30;47291 B16704.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14526 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-143859) 33554432, degreeTerms% "14526 1;14530 -1;24428 -1;25595 -1;32941 -1;35587 -1;32944 -2;35594 -2;41391 -2;41846 -2;44996 -1;45072 -1;45931 -1;46101 -1;32956 -1;35602 -1;45000 -1;45077 -1;41395 -2;41858 -2;45936 -2;46119 -2;45944 -1;46128 -1;47267 -1;47291 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14530 B16704.0;24428 B16704.62;25595 B16704.59;32941 B16704.3;35587 B16704.4;32944 B16704.36;35594 B16704.37;41391 B16704.7;41846 B16704.8;32944 B16704.63;35594 B16704.61;41391 B16704.11;41846 B16704.12;44996 B16704.40;45072 B16704.41;45931 B16704.15;46101 B16704.16;32956 B16704.52;35602 B16704.53;45000 B16704.19;45077 B16704.20;41395 B16704.44;41858 B16704.45;45936 B16704.23;46119 B16704.24;41395 B16704.56;41858 B16704.57;45936 B16704.27;46119 B16704.28;45944 B16704.48;46128 B16704.49;47267 B16704.31;47291 B16704.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14526 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-34315) 4194304, degreeTerms% "14526 1;14529 -1;30464 -1;32909 -1;32941 -1;35587 -1;37551 -2;41367 -2;41391 -2;41846 -2;42925 -1;45894 -1;45931 -1;46101 -1;40352 -1;44982 -1;45000 -1;45077 -1;42919 -2;45913 -2;45936 -2;46119 -2;43542 -1;47262 -1;47267 -1;47291 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14529 B16704.0;30464 B16704.1;32909 B16704.2;32941 B16704.3;35587 B16704.4;37551 B16704.5;41367 B16704.6;41391 B16704.7;41846 B16704.8;37551 B16704.9;41367 B16704.10;41391 B16704.11;41846 B16704.12;42925 B16704.13;45894 B16704.14;45931 B16704.15;46101 B16704.16;40352 B16704.17;44982 B16704.18;45000 B16704.19;45077 B16704.20;42919 B16704.21;45913 B16704.22;45936 B16704.23;46119 B16704.24;42919 B16704.25;45913 B16704.26;45936 B16704.27;46119 B16704.28;43542 B16704.99;47262 B16704.30;47267 B16704.31;47291 B16704.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14526 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1921) 262144, degreeTerms% "14526 1;14528 -1;30467 -1;32915 -1;32944 -1;35594 -1;37551 -1;41367 -1;41391 -1;41846 -1;40345 -1;44974 -1;44996 -1;45072 -1;42925 -1;45894 -1;45931 -1;46101 -1;37561 -1;41381 -1;41395 -1;41858 -1;42919 -1;45913 -1;45936 -1;46119 -1;42939 -1;45924 -1;45944 -1;46128 -1;43542 -1;47262 -1;47267 -1;47291 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14528 B16704.33;30467 B16704.34;32915 B16704.35;32944 B16704.36;35594 B16704.37;37551 B16704.5;41367 B16704.6;41391 B16704.7;41846 B16704.8;40345 B16704.38;44974 B16704.39;44996 B16704.40;45072 B16704.41;42925 B16704.13;45894 B16704.14;45931 B16704.15;46101 B16704.16;37561 B16704.42;41381 B16704.43;41395 B16704.44;41858 B16704.45;42919 B16704.21;45913 B16704.22;45936 B16704.23;46119 B16704.24;42939 B16704.46;45924 B16704.47;45944 B16704.48;46128 B16704.49;43542 B16704.99;47262 B16704.30;47267 B16704.31;47291 B16704.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1921) 262144, degreeTerms% "14526 1;14528 -1;30467 -1;32915 -1;32944 -1;35594 -1;37551 -1;41367 -1;41391 -1;41846 -1;40345 -1;44974 -1;44996 -1;45072 -1;42925 -1;45894 -1;45931 -1;46101 -1;37561 -1;41381 -1;41395 -1;41858 -1;42919 -1;45913 -1;45936 -1;46119 -1;42939 -1;45924 -1;45944 -1;46128 -1;43542 -1;47262 -1;47267 -1;47291 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14526 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-241539) 33554432, degreeTerms% "14526 1;14527 -1;30483 -1;32928 -1;32956 -1;35602 -1;40352 -1;44982 -1;45000 -1;45077 -1;37561 -2;41381 -2;41395 -2;41858 -2;42919 -2;45913 -2;45936 -2;46119 -2;42939 -1;45924 -1;45944 -1;46128 -1;43542 -1;47262 -1;47267 -1;47291 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14527 B16704.0;30483 B16704.50;32928 B16704.51;32956 B16704.52;35602 B16704.53;40352 B16704.17;44982 B16704.18;45000 B16704.19;45077 B16704.20;37561 B16704.42;41381 B16704.43;41395 B16704.44;41858 B16704.45;42919 B16704.21;45913 B16704.22;45936 B16704.23;46119 B16704.24;37561 B16704.54;41381 B16704.55;41395 B16704.56;41858 B16704.57;42919 B16704.25;45913 B16704.26;45936 B16704.27;46119 B16704.28;42939 B16704.46;45924 B16704.47;45944 B16704.48;46128 B16704.49;43542 B16704.99;47262 B16704.30;47267 B16704.31;47291 B16704.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14532 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (43433) 33554432, degreeTerms% "14532 1;14535 -1;24429 -1;25599 -1;32942 -2;35603 -2;32957 -2;35606 -2;41402 -4;41865 -4;45004 -1;45080 -1;45949 -2;46133 -2;45007 -1;45082 -1;45955 -2;46139 -2;47268 -1;47292 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14535 B16704.74;24429 B16704.58;25599 B16704.59;32942 B16704.2;35603 B16704.4;32957 B16704.35;35606 B16704.37;41402 B16704.6;41865 B16704.8;32957 B16704.60;35606 B16704.61;41402 B16704.10;41865 B16704.12;45004 B16704.39;45080 B16704.41;45949 B16704.14;46133 B16704.16;32942 B16704.51;35603 B16704.53;45007 B16704.18;45082 B16704.20;41402 B16704.66;41865 B16704.67;45955 B16704.22;46139 B16704.24;41402 B16704.68;41865 B16704.69;45955 B16704.26;46139 B16704.28;45949 B16704.47;46133 B16704.49;47268 B16704.30;47292 B16704.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (43433) 33554432, degreeTerms% "14532 1;14535 -1;24429 -1;25599 -1;32942 -2;35603 -2;32957 -2;35606 -2;41402 -4;41865 -4;45004 -1;45080 -1;45949 -2;46133 -2;45007 -1;45082 -1;45955 -2;46139 -2;47268 -1;47292 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows16736
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16752

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14532 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-253757) 33554432, degreeTerms% "14532 1;14533 -1;30465 -1;32942 -2;35603 -1;37557 -2;41402 -4;41865 -2;42915 -1;45949 -2;46133 -1;40341 -1;45007 -2;45082 -1;42936 -2;45955 -4;46139 -2;43539 -1;47268 -2;47292 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14533 B16704.72;30465 B16704.1;32942 B16704.2;32942 B16704.3;35603 B16704.4;37557 B16704.5;41402 B16704.6;41402 B16704.7;41865 B16704.8;37557 B16704.9;41402 B16704.10;41402 B16704.11;41865 B16704.12;42915 B16704.13;45949 B16704.14;45949 B16704.15;46133 B16704.16;40341 B16704.17;45007 B16704.18;45007 B16704.19;45082 B16704.20;42936 B16704.21;45955 B16704.22;45955 B16704.23;46139 B16704.24;42936 B16704.25;45955 B16704.26;45955 B16704.27;46139 B16704.28;43539 B16704.29;47268 B16704.30;47268 B16704.31;47292 B16704.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14532 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-120805) 67108864, degreeTerms% "14532 1;14534 -1;30484 -1;32957 -2;35606 -1;37557 -2;41402 -4;41865 -2;40359 -1;45004 -2;45080 -1;42915 -2;45949 -4;46133 -2;42936 -1;45955 -2;46139 -1;43539 -1;47268 -2;47292 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14534 B16704.33;30484 B16704.34;32957 B16704.35;32957 B16704.36;35606 B16704.37;37557 B16704.5;41402 B16704.6;41402 B16704.7;41865 B16704.8;40359 B16704.38;45004 B16704.39;45004 B16704.40;45080 B16704.41;42915 B16704.13;45949 B16704.14;45949 B16704.15;46133 B16704.16;37557 B16704.73;41402 B16704.66;41402 B16704.70;41865 B16704.67;42936 B16704.21;45955 B16704.22;45955 B16704.23;46139 B16704.24;42915 B16704.46;45949 B16704.47;45949 B16704.48;46133 B16704.49;43539 B16704.29;47268 B16704.30;47268 B16704.31;47292 B16704.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-120805) 67108864, degreeTerms% "14532 1;14534 -1;30484 -1;32957 -2;35606 -1;37557 -2;41402 -4;41865 -2;40359 -1;45004 -2;45080 -1;42915 -2;45949 -4;46133 -2;42936 -1;45955 -2;46139 -1;43539 -1;47268 -2;47292 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14532 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-253757) 33554432, degreeTerms% "14532 1;14533 -1;30465 -1;32942 -2;35603 -1;40341 -1;45007 -2;45082 -1;37557 -2;41402 -4;41865 -2;42936 -2;45955 -4;46139 -2;42915 -1;45949 -2;46133 -1;43539 -1;47268 -2;47292 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14533 B16704.72;30465 B16704.1;32942 B16704.2;32942 B16704.3;35603 B16704.4;37557 B16704.5;41402 B16704.6;41402 B16704.7;41865 B16704.8;37557 B16704.9;41402 B16704.10;41402 B16704.11;41865 B16704.12;42915 B16704.13;45949 B16704.14;45949 B16704.15;46133 B16704.16;40341 B16704.17;45007 B16704.18;45007 B16704.19;45082 B16704.20;42936 B16704.21;45955 B16704.22;45955 B16704.23;46139 B16704.24;42936 B16704.25;45955 B16704.26;45955 B16704.27;46139 B16704.28;43539 B16704.29;47268 B16704.30;47268 B16704.31;47292 B16704.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14536 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-412143) 67108864, degreeTerms% "14536 1;14538 -1;24430 -1;25600 -1;32946 -4;35605 -4;41403 -4;41866 -4;45005 -2;45081 -2;45951 -4;46135 -4;47269 -1;47293 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14538 B16704.74;24430 B16704.58;25600 B16704.59;32946 B16704.2;35605 B16704.4;32946 B16704.35;35605 B16704.37;41403 B16704.6;41866 B16704.8;32946 B16704.60;35605 B16704.61;41403 B16704.10;41866 B16704.12;45005 B16704.39;45081 B16704.41;45951 B16704.14;46135 B16704.16;32946 B16704.51;35605 B16704.53;45005 B16704.18;45081 B16704.20;41403 B16704.43;41866 B16704.45;45951 B16704.22;46135 B16704.24;41403 B16704.55;41866 B16704.57;45951 B16704.26;46135 B16704.28;45951 B16704.47;46135 B16704.49;47269 B16704.30;47293 B16704.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-412143) 67108864, degreeTerms% "14536 1;14538 -1;24430 -1;25600 -1;32946 -4;35605 -4;41403 -4;41866 -4;45005 -2;45081 -2;45951 -4;46135 -4;47269 -1;47293 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14536 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-681749) 67108864, degreeTerms% "14536 1;14537 -1;30469 -1;32946 -2;35605 -1;37559 -2;41403 -4;41866 -2;42918 -3;45951 -6;46135 -3;40344 -1;45005 -2;45081 -1;43541 -1;47269 -2;47293 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14537 B16704.72;30469 B16704.1;32946 B16704.2;32946 B16704.3;35605 B16704.4;37559 B16704.5;41403 B16704.6;41403 B16704.7;41866 B16704.8;37559 B16704.9;41403 B16704.10;41403 B16704.11;41866 B16704.12;42918 B16704.13;45951 B16704.14;45951 B16704.15;46135 B16704.16;40344 B16704.17;45005 B16704.18;45005 B16704.19;45081 B16704.20;42918 B16704.21;45951 B16704.22;45951 B16704.23;46135 B16704.24;42918 B16704.25;45951 B16704.26;45951 B16704.27;46135 B16704.28;43541 B16704.29;47269 B16704.30;47269 B16704.31;47293 B16704.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14536 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-681749) 67108864, degreeTerms% "14536 1;14537 -1;30469 -1;32946 -2;35605 -1;37559 -2;41403 -4;41866 -2;40344 -1;45005 -2;45081 -1;42918 -3;45951 -6;46135 -3;43541 -1;47269 -2;47293 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14537 B16704.72;30469 B16704.1;32946 B16704.2;32946 B16704.3;35605 B16704.4;37559 B16704.5;41403 B16704.6;41403 B16704.7;41866 B16704.8;37559 B16704.9;41403 B16704.10;41403 B16704.11;41866 B16704.12;42918 B16704.13;45951 B16704.14;45951 B16704.15;46135 B16704.16;40344 B16704.17;45005 B16704.18;45005 B16704.19;45081 B16704.20;42918 B16704.21;45951 B16704.22;45951 B16704.23;46135 B16704.24;42918 B16704.25;45951 B16704.26;45951 B16704.27;46135 B16704.28;43541 B16704.29;47269 B16704.30;47269 B16704.31;47293 B16704.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-681749) 67108864, degreeTerms% "14536 1;14537 -1;30469 -1;32946 -2;35605 -1;37559 -2;41403 -4;41866 -2;40344 -1;45005 -2;45081 -1;42918 -3;45951 -6;46135 -3;43541 -1;47269 -2;47293 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6654, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14536 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-681749) 67108864, degreeTerms% "14536 1;14537 -1;30469 -1;32946 -2;35605 -1;40344 -1;45005 -2;45081 -1;37559 -2;41403 -4;41866 -2;42918 -3;45951 -6;46135 -3;43541 -1;47269 -2;47293 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14537 B16704.72;30469 B16704.1;32946 B16704.2;32946 B16704.3;35605 B16704.4;37559 B16704.5;41403 B16704.6;41403 B16704.7;41866 B16704.8;37559 B16704.9;41403 B16704.10;41403 B16704.11;41866 B16704.12;42918 B16704.13;45951 B16704.14;45951 B16704.15;46135 B16704.16;40344 B16704.17;45005 B16704.18;45005 B16704.19;45081 B16704.20;42918 B16704.21;45951 B16704.22;45951 B16704.23;46135 B16704.24;42918 B16704.25;45951 B16704.26;45951 B16704.27;46135 B16704.28;43541 B16704.29;47269 B16704.30;47269 B16704.31;47293 B16704.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14539 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-854609) 67108864, degreeTerms% "14539 1;14541 -1;24431 -1;25601 -1;33027 -4;35607 -4;41404 -4;41867 -4;45011 -2;45084 -2;45956 -4;46140 -4;47270 -1;47294 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14541 B16704.100;24431 B16704.101;25601 B16704.102;33027 B16704.103;35607 B16704.104;33027 B16704.105;35607 B16704.106;41404 B16704.107;41867 B16704.108;33027 B16704.109;35607 B16704.110;41404 B16704.111;41867 B16704.112;45011 B16704.113;45084 B16704.114;45956 B16704.115;46140 B16704.116;33027 B16704.117;35607 B16704.118;45011 B16704.119;45084 B16704.120;41404 B16704.121;41867 B16704.122;45956 B16704.123;46140 B16704.124;41404 B16704.125;41867 B16704.126;45956 B16704.127;46140 B16704.128;45956 B16704.129;46140 B16704.130;47270 B16704.131;47294 B16704.132"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-854609) 67108864, degreeTerms% "14539 1;14541 -1;24431 -1;25601 -1;33027 -4;35607 -4;41404 -4;41867 -4;45011 -2;45084 -2;45956 -4;46140 -4;47270 -1;47294 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14539 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-805175) 67108864, degreeTerms% "14539 1;14540 -1;30960 -1;33027 -2;35607 -1;39849 -2;41404 -4;41867 -2;45728 -3;45956 -6;46140 -3;44169 -1;45011 -2;45084 -1;47248 -1;47270 -2;47294 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14540 B16704.133;30960 B16704.134;33027 B16704.103;33027 B16704.135;35607 B16704.104;39849 B16704.136;41404 B16704.107;41404 B16704.137;41867 B16704.108;39849 B16704.138;41404 B16704.111;41404 B16704.139;41867 B16704.112;45728 B16704.140;45956 B16704.115;45956 B16704.141;46140 B16704.116;44169 B16704.142;45011 B16704.119;45011 B16704.143;45084 B16704.120;45728 B16704.144;45956 B16704.123;45956 B16704.145;46140 B16704.124;45728 B16704.146;45956 B16704.127;45956 B16704.147;46140 B16704.128;47248 B16704.148;47270 B16704.131;47270 B16704.149;47294 B16704.132"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14539 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-805175) 67108864, degreeTerms% "14539 1;14540 -1;30960 -1;33027 -2;35607 -1;39849 -2;41404 -4;41867 -2;44169 -1;45011 -2;45084 -1;45728 -3;45956 -6;46140 -3;47248 -1;47270 -2;47294 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14540 B16704.133;30960 B16704.134;33027 B16704.103;33027 B16704.135;35607 B16704.104;39849 B16704.136;41404 B16704.107;41404 B16704.137;41867 B16704.108;39849 B16704.138;41404 B16704.111;41404 B16704.139;41867 B16704.112;45728 B16704.140;45956 B16704.115;45956 B16704.141;46140 B16704.116;44169 B16704.142;45011 B16704.119;45011 B16704.143;45084 B16704.120;45728 B16704.144;45956 B16704.123;45956 B16704.145;46140 B16704.124;45728 B16704.146;45956 B16704.127;45956 B16704.147;46140 B16704.128;47248 B16704.148;47270 B16704.131;47270 B16704.149;47294 B16704.132"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-805175) 67108864, degreeTerms% "14539 1;14540 -1;30960 -1;33027 -2;35607 -1;39849 -2;41404 -4;41867 -2;44169 -1;45011 -2;45084 -1;45728 -3;45956 -6;46140 -3;47248 -1;47270 -2;47294 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14539 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-805175) 67108864, degreeTerms% "14539 1;14540 -1;30960 -1;33027 -2;35607 -1;44169 -1;45011 -2;45084 -1;39849 -2;41404 -4;41867 -2;45728 -3;45956 -6;46140 -3;47248 -1;47270 -2;47294 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14540 B16704.133;30960 B16704.134;33027 B16704.103;33027 B16704.135;35607 B16704.104;39849 B16704.136;41404 B16704.107;41404 B16704.137;41867 B16704.108;39849 B16704.138;41404 B16704.111;41404 B16704.139;41867 B16704.112;45728 B16704.140;45956 B16704.115;45956 B16704.141;46140 B16704.116;44169 B16704.142;45011 B16704.119;45011 B16704.143;45084 B16704.120;45728 B16704.144;45956 B16704.123;45956 B16704.145;46140 B16704.124;45728 B16704.146;45956 B16704.127;45956 B16704.147;46140 B16704.128;47248 B16704.148;47270 B16704.131;47270 B16704.149;47294 B16704.132"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16752
end
