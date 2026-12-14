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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows16320
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P026
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P045
public import ENReplay.Keys.P049
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P059
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069
public import ENReplay.Keys.P070
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072
public import ENReplay.Keys.P073
public import ENReplay.Keys.P074
public import ENReplay.Keys.P075
public import ENReplay.Keys.P076

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows16384

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14177 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-660139) 33554432, degreeTerms% "14177 1;14182 -1;23139 -1;24072 -1;29606 -2;34327 -2;36113 -1;40300 -1;31595 -1;34535 -1;39726 -2;40781 -2;44540 -1;44737 -1;38664 -1;45022 -1;41758 -2;45590 -2;43031 -1;46345 -1;45687 -1;45981 -1;46533 -2;46807 -2;46998 -1;47137 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14182 B16320.0;23139 B16320.61;24072 B16320.62;29606 B16320.2;34327 B16320.4;29606 B16320.34;34327 B16320.36;36113 B16320.6;40300 B16320.8;31595 B16320.67;34535 B16320.52;39726 B16320.10;40781 B16320.12;39726 B16320.38;40781 B16320.40;44540 B16320.14;44737 B16320.16;38664 B16320.58;45022 B16320.60;41758 B16320.18;45590 B16320.83;41758 B16320.42;45590 B16320.84;43031 B16320.22;46345 B16320.24;45687 B16320.68;45981 B16320.56;46533 B16320.26;46807 B16320.28;46533 B16320.69;46807 B16320.70;46998 B16320.30;47137 B16320.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14177 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-348119) 16777216, degreeTerms% "14177 1;14181 -1;23411 -1;24072 -1;31890 -2;34327 -2;39875 -1;40300 -1;31968 -1;34535 -1;40166 -2;40781 -2;44657 -1;44737 -1;44012 -1;45022 -1;45381 -2;45590 -2;46282 -1;46345 -1;45825 -1;45981 -1;46691 -2;46807 -2;47075 -1;47137 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14181 B16320.0;23411 B16320.65;24072 B16320.62;31890 B16320.3;34327 B16320.4;31890 B16320.35;34327 B16320.36;39875 B16320.7;40300 B16320.8;31968 B16320.51;34535 B16320.52;40166 B16320.11;40781 B16320.12;40166 B16320.39;40781 B16320.40;44657 B16320.15;44737 B16320.16;44012 B16320.59;45022 B16320.60;45381 B16320.19;45590 B16320.83;45381 B16320.43;45590 B16320.84;46282 B16320.23;46345 B16320.24;45825 B16320.55;45981 B16320.56;46691 B16320.27;46807 B16320.28;46691 B16320.47;46807 B16320.70;47075 B16320.31;47137 B16320.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14177 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-581077) 67108864, degreeTerms% "14177 1;14180 -1;26969 -1;29606 -1;31890 -1;34327 -1;33927 -1;36113 -1;39875 -1;40300 -1;38768 -1;39726 -1;40166 -1;40781 -1;44253 -1;44540 -1;44657 -1;44737 -1;39665 -1;41758 -1;45381 -1;45590 -1;42441 -1;43031 -1;46282 -1;46345 -1;46474 -1;46533 -1;46691 -1;46807 -1;46910 -1;46998 -1;47075 -1;47137 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14180 B16320.66;26969 B16320.1;29606 B16320.2;31890 B16320.3;34327 B16320.4;33927 B16320.5;36113 B16320.6;39875 B16320.7;40300 B16320.8;38768 B16320.9;39726 B16320.10;40166 B16320.11;40781 B16320.12;44253 B16320.13;44540 B16320.14;44657 B16320.15;44737 B16320.16;39665 B16320.17;41758 B16320.18;45381 B16320.19;45590 B16320.83;42441 B16320.21;43031 B16320.22;46282 B16320.23;46345 B16320.24;46474 B16320.25;46533 B16320.26;46691 B16320.27;46807 B16320.28;46910 B16320.29;46998 B16320.30;47075 B16320.31;47137 B16320.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-581077) 67108864, degreeTerms% "14177 1;14180 -1;26969 -1;29606 -1;31890 -1;34327 -1;33927 -1;36113 -1;39875 -1;40300 -1;38768 -1;39726 -1;40166 -1;40781 -1;44253 -1;44540 -1;44657 -1;44737 -1;39665 -1;41758 -1;45381 -1;45590 -1;42441 -1;43031 -1;46282 -1;46345 -1;46474 -1;46533 -1;46691 -1;46807 -1;46910 -1;46998 -1;47075 -1;47137 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14177 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-567253) 67108864, degreeTerms% "14177 1;14179 -1;30781 -1;31595 -1;31968 -1;34535 -1;38768 -2;39726 -2;40166 -2;40781 -2;44253 -1;44540 -1;44657 -1;44737 -1;44342 -1;45687 -1;45825 -1;45981 -1;46474 -2;46533 -2;46691 -2;46807 -2;46910 -1;46998 -1;47075 -1;47137 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14179 B16320.0;30781 B16320.49;31595 B16320.67;31968 B16320.51;34535 B16320.52;38768 B16320.9;39726 B16320.10;40166 B16320.11;40781 B16320.12;38768 B16320.37;39726 B16320.38;40166 B16320.39;40781 B16320.40;44253 B16320.13;44540 B16320.14;44657 B16320.15;44737 B16320.16;44342 B16320.53;45687 B16320.68;45825 B16320.55;45981 B16320.56;46474 B16320.25;46533 B16320.26;46691 B16320.27;46807 B16320.28;46474 B16320.45;46533 B16320.69;46691 B16320.47;46807 B16320.70;46910 B16320.29;46998 B16320.30;47075 B16320.31;47137 B16320.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14177 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-139375) 16777216, degreeTerms% "14177 1;14178 -1;37878 -1;38664 -1;44012 -1;45022 -1;39665 -2;41758 -2;45381 -2;45590 -2;42441 -1;43031 -1;46282 -1;46345 -1;44342 -1;45687 -1;45825 -1;45981 -1;46474 -2;46533 -2;46691 -2;46807 -2;46910 -1;46998 -1;47075 -1;47137 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14178 B16320.0;37878 B16320.57;38664 B16320.58;44012 B16320.59;45022 B16320.60;39665 B16320.17;41758 B16320.18;45381 B16320.19;45590 B16320.83;39665 B16320.41;41758 B16320.42;45381 B16320.43;45590 B16320.84;42441 B16320.21;43031 B16320.22;46282 B16320.23;46345 B16320.24;44342 B16320.53;45687 B16320.68;45825 B16320.55;45981 B16320.56;46474 B16320.25;46533 B16320.26;46691 B16320.27;46807 B16320.28;46474 B16320.45;46533 B16320.69;46691 B16320.47;46807 B16320.70;46910 B16320.29;46998 B16320.30;47075 B16320.31;47137 B16320.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14183 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-453735) 33554432, degreeTerms% "14183 1;14189 -1;23141 -1;24073 -1;29608 -1;34328 -1;29612 -1;34329 -1;36121 -1;40301 -1;31599 -1;34536 -1;39727 -1;40782 -1;39728 -1;40783 -1;44541 -1;44738 -1;38696 -1;45042 -1;41790 -1;45592 -1;41793 -1;45593 -1;43047 -1;46347 -1;45695 -1;45983 -1;46534 -1;46809 -1;46535 -1;46810 -1;47002 -1;47140 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14189 B16320.0;23141 B16320.61;24073 B16320.62;29608 B16320.2;34328 B16320.4;29612 B16320.34;34329 B16320.36;36121 B16320.6;40301 B16320.8;31599 B16320.67;34536 B16320.52;39727 B16320.10;40782 B16320.12;39728 B16320.38;40783 B16320.40;44541 B16320.14;44738 B16320.16;38696 B16320.58;45042 B16320.60;41790 B16320.18;45592 B16320.83;41793 B16320.42;45593 B16320.84;43047 B16320.22;46347 B16320.85;45695 B16320.68;45983 B16320.56;46534 B16320.26;46809 B16320.28;46535 B16320.69;46810 B16320.70;47002 B16320.30;47140 B16320.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14183 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-574931) 67108864, degreeTerms% "14183 1;14188 -1;23385 -1;24073 -1;31857 -1;34328 -1;31864 -1;34329 -1;39867 -1;40301 -1;31943 -1;34536 -1;40114 -1;40782 -1;40126 -1;40783 -1;44648 -1;44738 -1;43998 -1;45042 -1;45374 -1;45592 -1;45391 -1;45593 -1;46292 -1;46347 -1;45827 -1;45983 -1;46693 -1;46809 -1;46694 -1;46810 -1;47078 -1;47140 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14188 B16320.0;23385 B16320.65;24073 B16320.62;31857 B16320.71;34328 B16320.4;31864 B16320.35;34329 B16320.36;39867 B16320.86;40301 B16320.8;31943 B16320.51;34536 B16320.52;40114 B16320.11;40782 B16320.12;40126 B16320.39;40783 B16320.40;44648 B16320.87;44738 B16320.16;43998 B16320.59;45042 B16320.60;45374 B16320.72;45592 B16320.83;45391 B16320.43;45593 B16320.84;46292 B16320.23;46347 B16320.85;45827 B16320.55;45983 B16320.56;46693 B16320.27;46809 B16320.28;46694 B16320.47;46810 B16320.70;47078 B16320.31;47140 B16320.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14183 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-314169) 16777216, degreeTerms% "14183 1;14187 -1;26923 -1;29608 -1;31857 -1;34328 -1;33906 -1;36121 -1;39867 -1;40301 -1;38769 -1;39727 -1;40114 -1;40782 -1;44254 -1;44541 -1;44648 -1;44738 -1;39638 -1;41790 -1;45374 -1;45592 -1;42420 -1;43047 -1;46292 -1;46347 -1;46475 -1;46534 -1;46693 -1;46809 -1;46914 -1;47002 -1;47078 -1;47140 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14187 B16320.0;26923 B16320.1;29608 B16320.2;31857 B16320.71;34328 B16320.4;33906 B16320.5;36121 B16320.6;39867 B16320.86;40301 B16320.8;38769 B16320.9;39727 B16320.10;40114 B16320.11;40782 B16320.12;44254 B16320.13;44541 B16320.14;44648 B16320.87;44738 B16320.16;39638 B16320.17;41790 B16320.18;45374 B16320.72;45592 B16320.83;42420 B16320.21;43047 B16320.22;46292 B16320.23;46347 B16320.85;46475 B16320.25;46534 B16320.26;46693 B16320.27;46809 B16320.28;46914 B16320.29;47002 B16320.30;47078 B16320.31;47140 B16320.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14183 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1717837) 67108864, degreeTerms% "14183 1;14186 -1;26970 -1;29612 -1;31864 -1;34329 -1;33906 -1;36121 -1;39867 -1;40301 -1;38770 -1;39728 -1;40126 -1;40783 -1;44254 -1;44541 -1;44648 -1;44738 -1;39691 -1;41793 -1;45391 -1;45593 -1;42420 -1;43047 -1;46292 -1;46347 -1;46476 -1;46535 -1;46694 -1;46810 -1;46914 -1;47002 -1;47078 -1;47140 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14186 B16320.0;26970 B16320.33;29612 B16320.34;31864 B16320.35;34329 B16320.36;33906 B16320.5;36121 B16320.6;39867 B16320.86;40301 B16320.8;38770 B16320.37;39728 B16320.38;40126 B16320.39;40783 B16320.40;44254 B16320.13;44541 B16320.14;44648 B16320.87;44738 B16320.16;39691 B16320.41;41793 B16320.42;45391 B16320.43;45593 B16320.84;42420 B16320.21;43047 B16320.22;46292 B16320.23;46347 B16320.85;46476 B16320.45;46535 B16320.69;46694 B16320.47;46810 B16320.70;46914 B16320.29;47002 B16320.30;47078 B16320.31;47140 B16320.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14183 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-294473) 33554432, degreeTerms% "14183 1;14185 -1;30782 -1;31599 -1;31943 -1;34536 -1;38769 -1;39727 -1;40114 -1;40782 -1;38770 -1;39728 -1;40126 -1;40783 -1;44254 -1;44541 -1;44648 -1;44738 -1;44347 -1;45695 -1;45827 -1;45983 -1;46475 -1;46534 -1;46693 -1;46809 -1;46476 -1;46535 -1;46694 -1;46810 -1;46914 -1;47002 -1;47078 -1;47140 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14185 B16320.0;30782 B16320.49;31599 B16320.67;31943 B16320.51;34536 B16320.52;38769 B16320.9;39727 B16320.10;40114 B16320.11;40782 B16320.12;38770 B16320.37;39728 B16320.38;40126 B16320.39;40783 B16320.40;44254 B16320.13;44541 B16320.14;44648 B16320.87;44738 B16320.16;44347 B16320.53;45695 B16320.68;45827 B16320.55;45983 B16320.56;46475 B16320.25;46534 B16320.26;46693 B16320.27;46809 B16320.28;46476 B16320.45;46535 B16320.69;46694 B16320.47;46810 B16320.70;46914 B16320.29;47002 B16320.30;47078 B16320.31;47140 B16320.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14183 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1545135) 67108864, degreeTerms% "14183 1;14184 -1;37913 -1;38696 -1;43998 -1;45042 -1;39638 -1;41790 -1;45374 -1;45592 -1;39691 -1;41793 -1;45391 -1;45593 -1;42420 -1;43047 -1;46292 -1;46347 -1;44347 -1;45695 -1;45827 -1;45983 -1;46475 -1;46534 -1;46693 -1;46809 -1;46476 -1;46535 -1;46694 -1;46810 -1;46914 -1;47002 -1;47078 -1;47140 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14184 B16320.0;37913 B16320.57;38696 B16320.58;43998 B16320.59;45042 B16320.60;39638 B16320.17;41790 B16320.18;45374 B16320.72;45592 B16320.83;39691 B16320.41;41793 B16320.42;45391 B16320.43;45593 B16320.84;42420 B16320.21;43047 B16320.22;46292 B16320.23;46347 B16320.85;44347 B16320.53;45695 B16320.68;45827 B16320.55;45983 B16320.56;46475 B16320.25;46534 B16320.26;46693 B16320.27;46809 B16320.28;46476 B16320.45;46535 B16320.69;46694 B16320.47;46810 B16320.70;46914 B16320.29;47002 B16320.30;47078 B16320.31;47140 B16320.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14190 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-610025) 67108864, degreeTerms% "14190 1;14195 -1;23142 -1;24074 -1;29613 -2;34331 -2;36124 -1;40303 -1;31600 -1;34538 -1;39729 -2;40784 -2;44542 -1;44739 -1;38693 -1;45041 -1;41795 -2;45594 -2;43049 -1;46348 -1;45693 -1;45984 -1;46536 -2;46811 -2;47003 -1;47141 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14195 B16320.0;23142 B16320.61;24074 B16320.62;29613 B16320.2;34331 B16320.4;29613 B16320.34;34331 B16320.36;36124 B16320.6;40303 B16320.8;31600 B16320.67;34538 B16320.52;39729 B16320.10;40784 B16320.12;39729 B16320.38;40784 B16320.40;44542 B16320.14;44739 B16320.16;38693 B16320.58;45041 B16320.60;41795 B16320.18;45594 B16320.83;41795 B16320.42;45594 B16320.84;43049 B16320.22;46348 B16320.85;45693 B16320.68;45984 B16320.56;46536 B16320.26;46811 B16320.28;46536 B16320.69;46811 B16320.70;47003 B16320.30;47141 B16320.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14190 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-423975) 67108864, degreeTerms% "14190 1;14194 -1;23393 -1;24074 -1;31874 -2;34331 -2;39877 -1;40303 -1;31960 -1;34538 -1;40147 -2;40784 -2;44659 -1;44739 -1;43979 -1;45041 -1;45394 -2;45594 -2;46296 -1;46348 -1;45828 -1;45984 -1;46695 -2;46811 -2;47079 -1;47141 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14194 B16320.0;23393 B16320.65;24074 B16320.62;31874 B16320.71;34331 B16320.4;31874 B16320.76;34331 B16320.36;39877 B16320.7;40303 B16320.8;31960 B16320.51;34538 B16320.52;40147 B16320.11;40784 B16320.12;40147 B16320.39;40784 B16320.40;44659 B16320.15;44739 B16320.16;43979 B16320.59;45041 B16320.60;45394 B16320.19;45594 B16320.83;45394 B16320.43;45594 B16320.84;46296 B16320.23;46348 B16320.85;45828 B16320.55;45984 B16320.56;46695 B16320.27;46811 B16320.28;46695 B16320.47;46811 B16320.70;47079 B16320.31;47141 B16320.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14190 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-647415) 33554432, degreeTerms% "14190 1;14193 -1;26971 -1;29613 -1;31874 -1;34331 -1;33930 -1;36124 -1;39877 -1;40303 -1;38771 -1;39729 -1;40147 -1;40784 -1;44255 -1;44542 -1;44659 -1;44739 -1;39672 -1;41795 -1;45394 -1;45594 -1;42449 -1;43049 -1;46296 -1;46348 -1;46477 -1;46536 -1;46695 -1;46811 -1;46915 -1;47003 -1;47079 -1;47141 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14193 B16320.66;26971 B16320.1;29613 B16320.2;31874 B16320.71;34331 B16320.4;33930 B16320.5;36124 B16320.6;39877 B16320.7;40303 B16320.8;38771 B16320.9;39729 B16320.10;40147 B16320.11;40784 B16320.12;44255 B16320.13;44542 B16320.14;44659 B16320.15;44739 B16320.16;39672 B16320.17;41795 B16320.18;45394 B16320.19;45594 B16320.83;42449 B16320.21;43049 B16320.22;46296 B16320.23;46348 B16320.85;46477 B16320.25;46536 B16320.26;46695 B16320.27;46811 B16320.28;46915 B16320.29;47003 B16320.30;47079 B16320.31;47141 B16320.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-647415) 33554432, degreeTerms% "14190 1;14193 -1;26971 -1;29613 -1;31874 -1;34331 -1;33930 -1;36124 -1;39877 -1;40303 -1;38771 -1;39729 -1;40147 -1;40784 -1;44255 -1;44542 -1;44659 -1;44739 -1;39672 -1;41795 -1;45394 -1;45594 -1;42449 -1;43049 -1;46296 -1;46348 -1;46477 -1;46536 -1;46695 -1;46811 -1;46915 -1;47003 -1;47079 -1;47141 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows16384
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16400

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14190 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-232453) 33554432, degreeTerms% "14190 1;14192 -1;30783 -1;31600 -1;31960 -1;34538 -1;38771 -2;39729 -2;40147 -2;40784 -2;44255 -1;44542 -1;44659 -1;44739 -1;44343 -1;45693 -1;45828 -1;45984 -1;46477 -2;46536 -2;46695 -2;46811 -2;46915 -1;47003 -1;47079 -1;47141 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14192 B16320.0;30783 B16320.49;31600 B16320.67;31960 B16320.51;34538 B16320.52;38771 B16320.9;39729 B16320.10;40147 B16320.11;40784 B16320.12;38771 B16320.37;39729 B16320.38;40147 B16320.39;40784 B16320.40;44255 B16320.13;44542 B16320.14;44659 B16320.15;44739 B16320.16;44343 B16320.53;45693 B16320.68;45828 B16320.55;45984 B16320.56;46477 B16320.25;46536 B16320.26;46695 B16320.27;46811 B16320.28;46477 B16320.45;46536 B16320.69;46695 B16320.47;46811 B16320.70;46915 B16320.29;47003 B16320.30;47079 B16320.31;47141 B16320.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14190 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-163335) 67108864, degreeTerms% "14190 1;14191 -1;37886 -1;38693 -1;43979 -1;45041 -1;39672 -2;41795 -2;45394 -2;45594 -2;42449 -1;43049 -1;46296 -1;46348 -1;44343 -1;45693 -1;45828 -1;45984 -1;46477 -2;46536 -2;46695 -2;46811 -2;46915 -1;47003 -1;47079 -1;47141 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14191 B16320.0;37886 B16320.57;38693 B16320.58;43979 B16320.59;45041 B16320.60;39672 B16320.17;41795 B16320.18;45394 B16320.19;45594 B16320.83;39672 B16320.41;41795 B16320.42;45394 B16320.43;45594 B16320.84;42449 B16320.21;43049 B16320.22;46296 B16320.23;46348 B16320.85;44343 B16320.53;45693 B16320.68;45828 B16320.55;45984 B16320.56;46477 B16320.25;46536 B16320.26;46695 B16320.27;46811 B16320.28;46477 B16320.45;46536 B16320.69;46695 B16320.47;46811 B16320.70;46915 B16320.29;47003 B16320.30;47079 B16320.31;47141 B16320.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14196 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1337745) 67108864, degreeTerms% "14196 1;14201 -1;23143 -1;24075 -1;29609 -2;34332 -2;36120 -1;40304 -1;31601 -1;34541 -1;39731 -2;40786 -2;44543 -1;44740 -1;38695 -1;45044 -1;41789 -2;45597 -2;43046 -1;46349 -1;45696 -1;45988 -1;46541 -2;46816 -2;47004 -1;47142 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14201 B16320.0;23143 B16320.61;24075 B16320.62;29609 B16320.2;34332 B16320.4;29609 B16320.34;34332 B16320.36;36120 B16320.6;40304 B16320.8;31601 B16320.67;34541 B16320.52;39731 B16320.10;40786 B16320.12;39731 B16320.38;40786 B16320.40;44543 B16320.14;44740 B16320.16;38695 B16320.58;45044 B16320.60;41789 B16320.18;45597 B16320.83;41789 B16320.42;45597 B16320.84;43046 B16320.22;46349 B16320.85;45696 B16320.68;45988 B16320.56;46541 B16320.26;46816 B16320.28;46541 B16320.69;46816 B16320.70;47004 B16320.30;47142 B16320.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14196 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-512663) 33554432, degreeTerms% "14196 1;14200 -1;23412 -1;24075 -1;31886 -2;34332 -2;39878 -1;40304 -1;31971 -1;34541 -1;40168 -2;40786 -2;44660 -1;44740 -1;44027 -1;45044 -1;45363 -2;45597 -2;46291 -1;46349 -1;45832 -1;45988 -1;46700 -2;46816 -2;47080 -1;47142 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14200 B16320.0;23412 B16320.65;24075 B16320.62;31886 B16320.71;34332 B16320.4;31886 B16320.76;34332 B16320.36;39878 B16320.7;40304 B16320.8;31971 B16320.51;34541 B16320.52;40168 B16320.11;40786 B16320.12;40168 B16320.39;40786 B16320.40;44660 B16320.15;44740 B16320.16;44027 B16320.59;45044 B16320.60;45363 B16320.72;45597 B16320.83;45363 B16320.88;45597 B16320.84;46291 B16320.23;46349 B16320.85;45832 B16320.55;45988 B16320.56;46700 B16320.27;46816 B16320.28;46700 B16320.47;46816 B16320.70;47080 B16320.31;47142 B16320.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14196 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-253165) 33554432, degreeTerms% "14196 1;14199 -1;26933 -1;29609 -1;31886 -1;34332 -1;33884 -1;36120 -1;39878 -1;40304 -1;38772 -1;39731 -1;40168 -1;40786 -1;44256 -1;44543 -1;44660 -1;44740 -1;39627 -1;41789 -1;45363 -1;45597 -1;42396 -1;43046 -1;46291 -1;46349 -1;46481 -1;46541 -1;46700 -1;46816 -1;46916 -1;47004 -1;47080 -1;47142 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14199 B16320.66;26933 B16320.1;29609 B16320.2;31886 B16320.71;34332 B16320.4;33884 B16320.5;36120 B16320.6;39878 B16320.7;40304 B16320.8;38772 B16320.9;39731 B16320.10;40168 B16320.11;40786 B16320.12;44256 B16320.13;44543 B16320.14;44660 B16320.15;44740 B16320.16;39627 B16320.17;41789 B16320.18;45363 B16320.72;45597 B16320.83;42396 B16320.21;43046 B16320.22;46291 B16320.23;46349 B16320.85;46481 B16320.25;46541 B16320.26;46700 B16320.27;46816 B16320.28;46916 B16320.29;47004 B16320.30;47080 B16320.31;47142 B16320.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-253165) 33554432, degreeTerms% "14196 1;14199 -1;26933 -1;29609 -1;31886 -1;34332 -1;33884 -1;36120 -1;39878 -1;40304 -1;38772 -1;39731 -1;40168 -1;40786 -1;44256 -1;44543 -1;44660 -1;44740 -1;39627 -1;41789 -1;45363 -1;45597 -1;42396 -1;43046 -1;46291 -1;46349 -1;46481 -1;46541 -1;46700 -1;46816 -1;46916 -1;47004 -1;47080 -1;47142 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14196 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-216669) 16777216, degreeTerms% "14196 1;14198 -1;30784 -1;31601 -1;31971 -1;34541 -1;38772 -2;39731 -2;40168 -2;40786 -2;44256 -1;44543 -1;44660 -1;44740 -1;44348 -1;45696 -1;45832 -1;45988 -1;46481 -2;46541 -2;46700 -2;46816 -2;46916 -1;47004 -1;47080 -1;47142 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14198 B16320.0;30784 B16320.49;31601 B16320.67;31971 B16320.51;34541 B16320.52;38772 B16320.9;39731 B16320.10;40168 B16320.11;40786 B16320.12;38772 B16320.37;39731 B16320.38;40168 B16320.39;40786 B16320.40;44256 B16320.13;44543 B16320.14;44660 B16320.15;44740 B16320.16;44348 B16320.53;45696 B16320.68;45832 B16320.55;45988 B16320.56;46481 B16320.25;46541 B16320.26;46700 B16320.27;46816 B16320.28;46481 B16320.45;46541 B16320.69;46700 B16320.47;46816 B16320.70;46916 B16320.29;47004 B16320.30;47080 B16320.31;47142 B16320.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14196 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-479447) 67108864, degreeTerms% "14196 1;14197 -1;37912 -1;38695 -1;44027 -1;45044 -1;39627 -2;41789 -2;45363 -2;45597 -2;42396 -1;43046 -1;46291 -1;46349 -1;44348 -1;45696 -1;45832 -1;45988 -1;46481 -2;46541 -2;46700 -2;46816 -2;46916 -1;47004 -1;47080 -1;47142 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14197 B16320.0;37912 B16320.57;38695 B16320.58;44027 B16320.59;45044 B16320.60;39627 B16320.17;41789 B16320.18;45363 B16320.72;45597 B16320.83;39627 B16320.41;41789 B16320.42;45363 B16320.88;45597 B16320.84;42396 B16320.21;43046 B16320.22;46291 B16320.23;46349 B16320.85;44348 B16320.53;45696 B16320.68;45832 B16320.55;45988 B16320.56;46481 B16320.25;46541 B16320.26;46700 B16320.27;46816 B16320.28;46481 B16320.45;46541 B16320.69;46700 B16320.47;46816 B16320.70;46916 B16320.29;47004 B16320.30;47080 B16320.31;47142 B16320.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14202 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1488633) 67108864, degreeTerms% "14202 1;14208 -1;23144 -1;24076 -1;29610 -1;34333 -1;29614 -1;34335 -1;36122 -1;40306 -1;31597 -1;34539 -1;39730 -1;40785 -1;39733 -1;40787 -1;44544 -1;44741 -1;38697 -1;45045 -1;41792 -1;45598 -1;41794 -1;45599 -1;43048 -1;46350 -1;45691 -1;45987 -1;46540 -1;46815 -1;46542 -1;46817 -1;47005 -1;47143 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14208 B16320.0;23144 B16320.61;24076 B16320.62;29610 B16320.2;34333 B16320.4;29614 B16320.34;34335 B16320.36;36122 B16320.6;40306 B16320.8;31597 B16320.67;34539 B16320.52;39730 B16320.10;40785 B16320.12;39733 B16320.38;40787 B16320.40;44544 B16320.14;44741 B16320.16;38697 B16320.58;45045 B16320.60;41792 B16320.18;45598 B16320.83;41794 B16320.42;45599 B16320.84;43048 B16320.22;46350 B16320.85;45691 B16320.68;45987 B16320.56;46540 B16320.26;46815 B16320.28;46542 B16320.69;46817 B16320.70;47005 B16320.30;47143 B16320.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14202 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1168021) 67108864, degreeTerms% "14202 1;14207 -1;23413 -1;24076 -1;31891 -1;34333 -1;31893 -1;34335 -1;39880 -1;40306 -1;31969 -1;34539 -1;40167 -1;40785 -1;40170 -1;40787 -1;44662 -1;44741 -1;44028 -1;45045 -1;45390 -1;45598 -1;45392 -1;45599 -1;46294 -1;46350 -1;45831 -1;45987 -1;46699 -1;46815 -1;46701 -1;46817 -1;47081 -1;47143 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14207 B16320.0;23413 B16320.65;24076 B16320.62;31891 B16320.3;34333 B16320.4;31893 B16320.35;34335 B16320.36;39880 B16320.7;40306 B16320.8;31969 B16320.51;34539 B16320.52;40167 B16320.11;40785 B16320.12;40170 B16320.39;40787 B16320.40;44662 B16320.15;44741 B16320.16;44028 B16320.59;45045 B16320.60;45390 B16320.19;45598 B16320.83;45392 B16320.43;45599 B16320.84;46294 B16320.23;46350 B16320.85;45831 B16320.55;45987 B16320.56;46699 B16320.27;46815 B16320.28;46701 B16320.47;46817 B16320.70;47081 B16320.31;47143 B16320.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14202 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1635861) 67108864, degreeTerms% "14202 1;14206 -1;26942 -1;29610 -1;31891 -1;34333 -1;33914 -1;36122 -1;39880 -1;40306 -1;38752 -1;39730 -1;40167 -1;40785 -1;44257 -1;44544 -1;44662 -1;44741 -1;39648 -1;41792 -1;45390 -1;45598 -1;42436 -1;43048 -1;46294 -1;46350 -1;46456 -1;46540 -1;46699 -1;46815 -1;46917 -1;47005 -1;47081 -1;47143 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14206 B16320.0;26942 B16320.1;29610 B16320.2;31891 B16320.3;34333 B16320.4;33914 B16320.5;36122 B16320.6;39880 B16320.7;40306 B16320.8;38752 B16320.73;39730 B16320.10;40167 B16320.11;40785 B16320.12;44257 B16320.13;44544 B16320.14;44662 B16320.15;44741 B16320.16;39648 B16320.17;41792 B16320.18;45390 B16320.19;45598 B16320.83;42436 B16320.21;43048 B16320.22;46294 B16320.23;46350 B16320.85;46456 B16320.74;46540 B16320.26;46699 B16320.27;46815 B16320.28;46917 B16320.29;47005 B16320.30;47081 B16320.31;47143 B16320.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14202 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1215) 65536, degreeTerms% "14202 1;14205 -1;26972 -1;29614 -1;31893 -1;34335 -1;33914 -1;36122 -1;39880 -1;40306 -1;38774 -1;39733 -1;40170 -1;40787 -1;44257 -1;44544 -1;44662 -1;44741 -1;39692 -1;41794 -1;45392 -1;45599 -1;42436 -1;43048 -1;46294 -1;46350 -1;46482 -1;46542 -1;46701 -1;46817 -1;46917 -1;47005 -1;47081 -1;47143 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14205 B16320.0;26972 B16320.33;29614 B16320.34;31893 B16320.35;34335 B16320.36;33914 B16320.5;36122 B16320.6;39880 B16320.7;40306 B16320.8;38774 B16320.37;39733 B16320.38;40170 B16320.39;40787 B16320.40;44257 B16320.13;44544 B16320.14;44662 B16320.15;44741 B16320.16;39692 B16320.41;41794 B16320.42;45392 B16320.43;45599 B16320.84;42436 B16320.21;43048 B16320.22;46294 B16320.23;46350 B16320.85;46482 B16320.45;46542 B16320.69;46701 B16320.47;46817 B16320.70;46917 B16320.29;47005 B16320.30;47081 B16320.31;47143 B16320.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14202 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-923065) 33554432, degreeTerms% "14202 1;14204 -1;30777 -1;31597 -1;31969 -1;34539 -1;38752 -1;39730 -1;40167 -1;40785 -1;38774 -1;39733 -1;40170 -1;40787 -1;44257 -1;44544 -1;44662 -1;44741 -1;44340 -1;45691 -1;45831 -1;45987 -1;46456 -1;46540 -1;46699 -1;46815 -1;46482 -1;46542 -1;46701 -1;46817 -1;46917 -1;47005 -1;47081 -1;47143 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14204 B16320.0;30777 B16320.49;31597 B16320.67;31969 B16320.51;34539 B16320.52;38752 B16320.73;39730 B16320.10;40167 B16320.11;40785 B16320.12;38774 B16320.37;39733 B16320.38;40170 B16320.39;40787 B16320.40;44257 B16320.13;44544 B16320.14;44662 B16320.15;44741 B16320.16;44340 B16320.53;45691 B16320.68;45831 B16320.55;45987 B16320.56;46456 B16320.74;46540 B16320.26;46699 B16320.27;46815 B16320.28;46482 B16320.45;46542 B16320.69;46701 B16320.47;46817 B16320.70;46917 B16320.29;47005 B16320.30;47081 B16320.31;47143 B16320.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14202 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1395277) 67108864, degreeTerms% "14202 1;14203 -1;37914 -1;38697 -1;44028 -1;45045 -1;39648 -1;41792 -1;45390 -1;45598 -1;39692 -1;41794 -1;45392 -1;45599 -1;42436 -1;43048 -1;46294 -1;46350 -1;44340 -1;45691 -1;45831 -1;45987 -1;46456 -1;46540 -1;46699 -1;46815 -1;46482 -1;46542 -1;46701 -1;46817 -1;46917 -1;47005 -1;47081 -1;47143 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14203 B16320.0;37914 B16320.57;38697 B16320.58;44028 B16320.59;45045 B16320.60;39648 B16320.17;41792 B16320.18;45390 B16320.19;45598 B16320.83;39692 B16320.41;41794 B16320.42;45392 B16320.43;45599 B16320.84;42436 B16320.21;43048 B16320.22;46294 B16320.23;46350 B16320.85;44340 B16320.53;45691 B16320.68;45831 B16320.55;45987 B16320.56;46456 B16320.74;46540 B16320.26;46699 B16320.27;46815 B16320.28;46482 B16320.45;46542 B16320.69;46701 B16320.47;46817 B16320.70;46917 B16320.29;47005 B16320.30;47081 B16320.31;47143 B16320.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14209 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1807397) 67108864, degreeTerms% "14209 1;14214 -1;23145 -1;24077 -1;29615 -2;34346 -2;36112 -1;40307 -1;31609 -1;34562 -1;39756 -2;40800 -2;44547 -1;44742 -1;38661 -1;45020 -1;41755 -2;45589 -2;43029 -1;46344 -1;45697 -1;46001 -1;46543 -2;46818 -2;47006 -1;47144 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14214 B16320.0;23145 B16320.61;24077 B16320.62;29615 B16320.2;34346 B16320.4;29615 B16320.34;34346 B16320.36;36112 B16320.6;40307 B16320.8;31609 B16320.67;34562 B16320.52;39756 B16320.10;40800 B16320.12;39756 B16320.38;40800 B16320.40;44547 B16320.14;44742 B16320.16;38661 B16320.58;45020 B16320.60;41755 B16320.18;45589 B16320.20;41755 B16320.42;45589 B16320.44;43029 B16320.22;46344 B16320.24;45697 B16320.68;46001 B16320.56;46543 B16320.26;46818 B16320.28;46543 B16320.69;46818 B16320.70;47006 B16320.30;47144 B16320.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14209 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-837871) 33554432, degreeTerms% "14209 1;14213 -1;23414 -1;24077 -1;31894 -2;34346 -2;39881 -1;40307 -1;31979 -1;34562 -1;40179 -2;40800 -2;44664 -1;44742 -1;44009 -1;45020 -1;45380 -2;45589 -2;46281 -1;46344 -1;45845 -1;46001 -1;46714 -2;46818 -2;47082 -1;47144 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14213 B16320.0;23414 B16320.65;24077 B16320.62;31894 B16320.3;34346 B16320.4;31894 B16320.35;34346 B16320.36;39881 B16320.7;40307 B16320.8;31979 B16320.51;34562 B16320.52;40179 B16320.11;40800 B16320.12;40179 B16320.39;40800 B16320.40;44664 B16320.15;44742 B16320.16;44009 B16320.59;45020 B16320.60;45380 B16320.19;45589 B16320.20;45380 B16320.43;45589 B16320.44;46281 B16320.23;46344 B16320.24;45845 B16320.55;46001 B16320.56;46714 B16320.27;46818 B16320.28;46714 B16320.47;46818 B16320.70;47082 B16320.31;47144 B16320.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16400
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16416

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14209 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-772781) 33554432, degreeTerms% "14209 1;14212 -1;26973 -1;29615 -1;31894 -1;34346 -1;33926 -1;36112 -1;39881 -1;40307 -1;38784 -1;39756 -1;40179 -1;40800 -1;44260 -1;44547 -1;44664 -1;44742 -1;39660 -1;41755 -1;45380 -1;45589 -1;42439 -1;43029 -1;46281 -1;46344 -1;46492 -1;46543 -1;46714 -1;46818 -1;46918 -1;47006 -1;47082 -1;47144 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14212 B16320.66;26973 B16320.1;29615 B16320.2;31894 B16320.3;34346 B16320.4;33926 B16320.5;36112 B16320.6;39881 B16320.7;40307 B16320.8;38784 B16320.9;39756 B16320.10;40179 B16320.11;40800 B16320.12;44260 B16320.13;44547 B16320.14;44664 B16320.15;44742 B16320.16;39660 B16320.17;41755 B16320.18;45380 B16320.19;45589 B16320.20;42439 B16320.21;43029 B16320.22;46281 B16320.23;46344 B16320.24;46492 B16320.25;46543 B16320.26;46714 B16320.27;46818 B16320.28;46918 B16320.29;47006 B16320.30;47082 B16320.31;47144 B16320.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-772781) 33554432, degreeTerms% "14209 1;14212 -1;26973 -1;29615 -1;31894 -1;34346 -1;33926 -1;36112 -1;39881 -1;40307 -1;38784 -1;39756 -1;40179 -1;40800 -1;44260 -1;44547 -1;44664 -1;44742 -1;39660 -1;41755 -1;45380 -1;45589 -1;42439 -1;43029 -1;46281 -1;46344 -1;46492 -1;46543 -1;46714 -1;46818 -1;46918 -1;47006 -1;47082 -1;47144 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14209 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2105705) 67108864, degreeTerms% "14209 1;14211 -1;30816 -1;31609 -1;31979 -1;34562 -1;38784 -2;39756 -2;40179 -2;40800 -2;44260 -1;44547 -1;44664 -1;44742 -1;44369 -1;45697 -1;45845 -1;46001 -1;46492 -2;46543 -2;46714 -2;46818 -2;46918 -1;47006 -1;47082 -1;47144 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14211 B16320.0;30816 B16320.49;31609 B16320.67;31979 B16320.51;34562 B16320.52;38784 B16320.9;39756 B16320.10;40179 B16320.11;40800 B16320.12;38784 B16320.37;39756 B16320.38;40179 B16320.39;40800 B16320.40;44260 B16320.13;44547 B16320.14;44664 B16320.15;44742 B16320.16;44369 B16320.53;45697 B16320.68;45845 B16320.55;46001 B16320.56;46492 B16320.25;46543 B16320.26;46714 B16320.27;46818 B16320.28;46492 B16320.45;46543 B16320.69;46714 B16320.47;46818 B16320.70;46918 B16320.29;47006 B16320.30;47082 B16320.31;47144 B16320.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14209 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-404389) 16777216, degreeTerms% "14209 1;14210 -1;37873 -1;38661 -1;44009 -1;45020 -1;39660 -2;41755 -2;45380 -2;45589 -2;42439 -1;43029 -1;46281 -1;46344 -1;44369 -1;45697 -1;45845 -1;46001 -1;46492 -2;46543 -2;46714 -2;46818 -2;46918 -1;47006 -1;47082 -1;47144 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14210 B16320.0;37873 B16320.57;38661 B16320.58;44009 B16320.59;45020 B16320.60;39660 B16320.17;41755 B16320.18;45380 B16320.19;45589 B16320.20;39660 B16320.41;41755 B16320.42;45380 B16320.43;45589 B16320.44;42439 B16320.21;43029 B16320.22;46281 B16320.23;46344 B16320.24;44369 B16320.53;45697 B16320.68;45845 B16320.55;46001 B16320.56;46492 B16320.25;46543 B16320.26;46714 B16320.27;46818 B16320.28;46492 B16320.45;46543 B16320.69;46714 B16320.47;46818 B16320.70;46918 B16320.29;47006 B16320.30;47082 B16320.31;47144 B16320.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14215 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-876845) 67108864, degreeTerms% "14215 1;14221 -1;23147 -1;24079 -1;29617 -1;34347 -1;29621 -1;34348 -1;36115 -1;40308 -1;31613 -1;34563 -1;39757 -1;40801 -1;39758 -1;40802 -1;44548 -1;44743 -1;38669 -1;45025 -1;41760 -1;45592 -1;41763 -1;45595 -1;43033 -1;46347 -1;45704 -1;46003 -1;46544 -1;46820 -1;46545 -1;46821 -1;47010 -1;47146 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14221 B16320.0;23147 B16320.61;24079 B16320.62;29617 B16320.2;34347 B16320.4;29621 B16320.34;34348 B16320.36;36115 B16320.6;40308 B16320.8;31613 B16320.67;34563 B16320.52;39757 B16320.10;40801 B16320.12;39758 B16320.38;40802 B16320.40;44548 B16320.14;44743 B16320.16;38669 B16320.58;45025 B16320.60;41760 B16320.18;45592 B16320.20;41763 B16320.42;45595 B16320.44;43033 B16320.22;46347 B16320.24;45704 B16320.68;46003 B16320.56;46544 B16320.26;46820 B16320.28;46545 B16320.69;46821 B16320.70;47010 B16320.30;47146 B16320.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14215 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-901293) 67108864, degreeTerms% "14215 1;14220 -1;23386 -1;24079 -1;31858 -1;34347 -1;31865 -1;34348 -1;39868 -1;40308 -1;31946 -1;34563 -1;40116 -1;40801 -1;40128 -1;40802 -1;44649 -1;44743 -1;43994 -1;45025 -1;45373 -1;45592 -1;45384 -1;45595 -1;46284 -1;46347 -1;45847 -1;46003 -1;46716 -1;46820 -1;46717 -1;46821 -1;47084 -1;47146 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14220 B16320.0;23386 B16320.65;24079 B16320.62;31858 B16320.71;34347 B16320.4;31865 B16320.35;34348 B16320.36;39868 B16320.86;40308 B16320.8;31946 B16320.51;34563 B16320.52;40116 B16320.11;40801 B16320.12;40128 B16320.39;40802 B16320.40;44649 B16320.87;44743 B16320.16;43994 B16320.59;45025 B16320.60;45373 B16320.72;45592 B16320.20;45384 B16320.43;45595 B16320.44;46284 B16320.23;46347 B16320.24;45847 B16320.55;46003 B16320.56;46716 B16320.27;46820 B16320.28;46717 B16320.47;46821 B16320.70;47084 B16320.31;47146 B16320.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14215 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-637999) 33554432, degreeTerms% "14215 1;14219 -1;26924 -1;29617 -1;31858 -1;34347 -1;33905 -1;36115 -1;39868 -1;40308 -1;38773 -1;39757 -1;40116 -1;40801 -1;44261 -1;44548 -1;44649 -1;44743 -1;39633 -1;41760 -1;45373 -1;45592 -1;42418 -1;43033 -1;46284 -1;46347 -1;46478 -1;46544 -1;46716 -1;46820 -1;46922 -1;47010 -1;47084 -1;47146 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14219 B16320.0;26924 B16320.1;29617 B16320.2;31858 B16320.71;34347 B16320.4;33905 B16320.5;36115 B16320.6;39868 B16320.86;40308 B16320.8;38773 B16320.73;39757 B16320.10;40116 B16320.11;40801 B16320.12;44261 B16320.13;44548 B16320.14;44649 B16320.87;44743 B16320.16;39633 B16320.17;41760 B16320.18;45373 B16320.72;45592 B16320.20;42418 B16320.21;43033 B16320.22;46284 B16320.23;46347 B16320.24;46478 B16320.74;46544 B16320.26;46716 B16320.27;46820 B16320.28;46922 B16320.29;47010 B16320.30;47084 B16320.31;47146 B16320.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14215 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-627979) 33554432, degreeTerms% "14215 1;14218 -1;26974 -1;29621 -1;31865 -1;34348 -1;33905 -1;36115 -1;39868 -1;40308 -1;38785 -1;39758 -1;40128 -1;40802 -1;44261 -1;44548 -1;44649 -1;44743 -1;39666 -1;41763 -1;45384 -1;45595 -1;42418 -1;43033 -1;46284 -1;46347 -1;46493 -1;46545 -1;46717 -1;46821 -1;46922 -1;47010 -1;47084 -1;47146 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14218 B16320.0;26974 B16320.33;29621 B16320.34;31865 B16320.35;34348 B16320.36;33905 B16320.5;36115 B16320.6;39868 B16320.86;40308 B16320.8;38785 B16320.37;39758 B16320.38;40128 B16320.39;40802 B16320.40;44261 B16320.13;44548 B16320.14;44649 B16320.87;44743 B16320.16;39666 B16320.41;41763 B16320.42;45384 B16320.43;45595 B16320.44;42418 B16320.21;43033 B16320.22;46284 B16320.23;46347 B16320.24;46493 B16320.45;46545 B16320.69;46717 B16320.47;46821 B16320.70;46922 B16320.29;47010 B16320.30;47084 B16320.31;47146 B16320.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14215 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-413531) 33554432, degreeTerms% "14215 1;14217 -1;30817 -1;31613 -1;31946 -1;34563 -1;38773 -1;39757 -1;40116 -1;40801 -1;38785 -1;39758 -1;40128 -1;40802 -1;44261 -1;44548 -1;44649 -1;44743 -1;44374 -1;45704 -1;45847 -1;46003 -1;46478 -1;46544 -1;46716 -1;46820 -1;46493 -1;46545 -1;46717 -1;46821 -1;46922 -1;47010 -1;47084 -1;47146 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14217 B16320.0;30817 B16320.49;31613 B16320.67;31946 B16320.51;34563 B16320.52;38773 B16320.73;39757 B16320.10;40116 B16320.11;40801 B16320.12;38785 B16320.37;39758 B16320.38;40128 B16320.39;40802 B16320.40;44261 B16320.13;44548 B16320.14;44649 B16320.87;44743 B16320.16;44374 B16320.53;45704 B16320.68;45847 B16320.55;46003 B16320.56;46478 B16320.74;46544 B16320.26;46716 B16320.27;46820 B16320.28;46493 B16320.45;46545 B16320.69;46717 B16320.47;46821 B16320.70;46922 B16320.29;47010 B16320.30;47084 B16320.31;47146 B16320.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14215 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1524613) 67108864, degreeTerms% "14215 1;14216 -1;37880 -1;38669 -1;43994 -1;45025 -1;39633 -1;41760 -1;45373 -1;45592 -1;39666 -1;41763 -1;45384 -1;45595 -1;42418 -1;43033 -1;46284 -1;46347 -1;44374 -1;45704 -1;45847 -1;46003 -1;46478 -1;46544 -1;46716 -1;46820 -1;46493 -1;46545 -1;46717 -1;46821 -1;46922 -1;47010 -1;47084 -1;47146 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14216 B16320.0;37880 B16320.57;38669 B16320.58;43994 B16320.59;45025 B16320.60;39633 B16320.17;41760 B16320.18;45373 B16320.72;45592 B16320.20;39666 B16320.41;41763 B16320.42;45384 B16320.43;45595 B16320.44;42418 B16320.21;43033 B16320.22;46284 B16320.23;46347 B16320.24;44374 B16320.53;45704 B16320.68;45847 B16320.55;46003 B16320.56;46478 B16320.74;46544 B16320.26;46716 B16320.27;46820 B16320.28;46493 B16320.45;46545 B16320.69;46717 B16320.47;46821 B16320.70;46922 B16320.29;47010 B16320.30;47084 B16320.31;47146 B16320.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14222 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-187443) 33554432, degreeTerms% "14222 1;14227 -1;23148 -1;24080 -1;29622 -2;34350 -2;36117 -1;40310 -1;31614 -1;34565 -1;39759 -2;40803 -2;44549 -1;44744 -1;38666 -1;45024 -1;41765 -2;45598 -2;43035 -1;46350 -1;45702 -1;46004 -1;46546 -2;46822 -2;47011 -1;47147 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14227 B16320.0;23148 B16320.61;24080 B16320.62;29622 B16320.2;34350 B16320.4;29622 B16320.34;34350 B16320.36;36117 B16320.6;40310 B16320.8;31614 B16320.67;34565 B16320.52;39759 B16320.10;40803 B16320.12;39759 B16320.38;40803 B16320.40;44549 B16320.14;44744 B16320.16;38666 B16320.58;45024 B16320.60;41765 B16320.18;45598 B16320.20;41765 B16320.42;45598 B16320.44;43035 B16320.22;46350 B16320.24;45702 B16320.68;46004 B16320.56;46546 B16320.26;46822 B16320.28;46546 B16320.69;46822 B16320.70;47011 B16320.30;47147 B16320.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14222 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-675921) 67108864, degreeTerms% "14222 1;14226 -1;23394 -1;24080 -1;31875 -2;34350 -2;39882 -1;40310 -1;31962 -1;34565 -1;40149 -2;40803 -2;44665 -1;44744 -1;43976 -1;45024 -1;45387 -2;45598 -2;46288 -1;46350 -1;45848 -1;46004 -1;46718 -2;46822 -2;47085 -1;47147 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14226 B16320.0;23394 B16320.65;24080 B16320.62;31875 B16320.71;34350 B16320.4;31875 B16320.76;34350 B16320.36;39882 B16320.7;40310 B16320.8;31962 B16320.51;34565 B16320.52;40149 B16320.11;40803 B16320.12;40149 B16320.39;40803 B16320.40;44665 B16320.15;44744 B16320.16;43976 B16320.59;45024 B16320.60;45387 B16320.19;45598 B16320.20;45387 B16320.43;45598 B16320.44;46288 B16320.23;46350 B16320.24;45848 B16320.55;46004 B16320.56;46718 B16320.27;46822 B16320.28;46718 B16320.47;46822 B16320.70;47085 B16320.31;47147 B16320.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14222 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-280849) 16777216, degreeTerms% "14222 1;14225 -1;26975 -1;29622 -1;31875 -1;34350 -1;33928 -1;36117 -1;39882 -1;40310 -1;38786 -1;39759 -1;40149 -1;40803 -1;44262 -1;44549 -1;44665 -1;44744 -1;39661 -1;41765 -1;45387 -1;45598 -1;42442 -1;43035 -1;46288 -1;46350 -1;46494 -1;46546 -1;46718 -1;46822 -1;46923 -1;47011 -1;47085 -1;47147 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14225 B16320.66;26975 B16320.1;29622 B16320.2;31875 B16320.71;34350 B16320.4;33928 B16320.5;36117 B16320.6;39882 B16320.7;40310 B16320.8;38786 B16320.9;39759 B16320.10;40149 B16320.11;40803 B16320.12;44262 B16320.13;44549 B16320.14;44665 B16320.15;44744 B16320.16;39661 B16320.17;41765 B16320.18;45387 B16320.19;45598 B16320.20;42442 B16320.21;43035 B16320.22;46288 B16320.23;46350 B16320.24;46494 B16320.25;46546 B16320.26;46718 B16320.27;46822 B16320.28;46923 B16320.29;47011 B16320.30;47085 B16320.31;47147 B16320.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-280849) 16777216, degreeTerms% "14222 1;14225 -1;26975 -1;29622 -1;31875 -1;34350 -1;33928 -1;36117 -1;39882 -1;40310 -1;38786 -1;39759 -1;40149 -1;40803 -1;44262 -1;44549 -1;44665 -1;44744 -1;39661 -1;41765 -1;45387 -1;45598 -1;42442 -1;43035 -1;46288 -1;46350 -1;46494 -1;46546 -1;46718 -1;46822 -1;46923 -1;47011 -1;47085 -1;47147 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14222 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-997611) 67108864, degreeTerms% "14222 1;14224 -1;30818 -1;31614 -1;31962 -1;34565 -1;38786 -2;39759 -2;40149 -2;40803 -2;44262 -1;44549 -1;44665 -1;44744 -1;44370 -1;45702 -1;45848 -1;46004 -1;46494 -2;46546 -2;46718 -2;46822 -2;46923 -1;47011 -1;47085 -1;47147 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14224 B16320.0;30818 B16320.49;31614 B16320.67;31962 B16320.51;34565 B16320.52;38786 B16320.9;39759 B16320.10;40149 B16320.11;40803 B16320.12;38786 B16320.37;39759 B16320.38;40149 B16320.39;40803 B16320.40;44262 B16320.13;44549 B16320.14;44665 B16320.15;44744 B16320.16;44370 B16320.53;45702 B16320.68;45848 B16320.55;46004 B16320.56;46494 B16320.25;46546 B16320.26;46718 B16320.27;46822 B16320.28;46494 B16320.45;46546 B16320.69;46718 B16320.47;46822 B16320.70;46923 B16320.29;47011 B16320.30;47085 B16320.31;47147 B16320.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14222 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1308457) 67108864, degreeTerms% "14222 1;14223 -1;37874 -1;38666 -1;43976 -1;45024 -1;39661 -2;41765 -2;45387 -2;45598 -2;42442 -1;43035 -1;46288 -1;46350 -1;44370 -1;45702 -1;45848 -1;46004 -1;46494 -2;46546 -2;46718 -2;46822 -2;46923 -1;47011 -1;47085 -1;47147 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14223 B16320.0;37874 B16320.57;38666 B16320.58;43976 B16320.59;45024 B16320.60;39661 B16320.17;41765 B16320.18;45387 B16320.19;45598 B16320.20;39661 B16320.41;41765 B16320.42;45387 B16320.43;45598 B16320.44;42442 B16320.21;43035 B16320.22;46288 B16320.23;46350 B16320.24;44370 B16320.53;45702 B16320.68;45848 B16320.55;46004 B16320.56;46494 B16320.25;46546 B16320.26;46718 B16320.27;46822 B16320.28;46494 B16320.45;46546 B16320.69;46718 B16320.47;46822 B16320.70;46923 B16320.29;47011 B16320.30;47085 B16320.31;47147 B16320.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16416
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16432

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14228 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-505187) 67108864, degreeTerms% "14228 1;14233 -1;23149 -1;24082 -1;29618 -2;34351 -2;36114 -1;40311 -1;31615 -1;34568 -1;39761 -2;40805 -2;44550 -1;44745 -1;38668 -1;45028 -1;41759 -2;45591 -2;43032 -1;46346 -1;45705 -1;46008 -1;46547 -2;46823 -2;47012 -1;47148 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14233 B16320.0;23149 B16320.61;24082 B16320.62;29618 B16320.2;34351 B16320.4;29618 B16320.34;34351 B16320.36;36114 B16320.6;40311 B16320.8;31615 B16320.67;34568 B16320.52;39761 B16320.10;40805 B16320.12;39761 B16320.38;40805 B16320.40;44550 B16320.14;44745 B16320.16;38668 B16320.58;45028 B16320.60;41759 B16320.18;45591 B16320.20;41759 B16320.42;45591 B16320.44;43032 B16320.22;46346 B16320.24;45705 B16320.68;46008 B16320.56;46547 B16320.63;46823 B16320.64;46547 B16320.46;46823 B16320.48;47012 B16320.30;47148 B16320.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14228 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-354777) 67108864, degreeTerms% "14228 1;14232 -1;23415 -1;24082 -1;31887 -2;34351 -2;39883 -1;40311 -1;31982 -1;34568 -1;40181 -2;40805 -2;44666 -1;44745 -1;44013 -1;45028 -1;45362 -2;45591 -2;46283 -1;46346 -1;45852 -1;46008 -1;46723 -2;46823 -2;47086 -1;47148 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14232 B16320.0;23415 B16320.65;24082 B16320.62;31887 B16320.71;34351 B16320.4;31887 B16320.76;34351 B16320.36;39883 B16320.7;40311 B16320.8;31982 B16320.51;34568 B16320.52;40181 B16320.11;40805 B16320.12;40181 B16320.39;40805 B16320.40;44666 B16320.15;44745 B16320.16;44013 B16320.59;45028 B16320.60;45362 B16320.72;45591 B16320.20;45362 B16320.88;45591 B16320.44;46283 B16320.23;46346 B16320.24;45852 B16320.55;46008 B16320.56;46723 B16320.27;46823 B16320.64;46723 B16320.47;46823 B16320.48;47086 B16320.31;47148 B16320.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14228 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-352577) 67108864, degreeTerms% "14228 1;14231 -1;26934 -1;29618 -1;31887 -1;34351 -1;33883 -1;36114 -1;39883 -1;40311 -1;38781 -1;39761 -1;40181 -1;40805 -1;44263 -1;44550 -1;44666 -1;44745 -1;39622 -1;41759 -1;45362 -1;45591 -1;42394 -1;43032 -1;46283 -1;46346 -1;46487 -1;46547 -1;46723 -1;46823 -1;46924 -1;47012 -1;47086 -1;47148 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14231 B16320.66;26934 B16320.1;29618 B16320.2;31887 B16320.71;34351 B16320.4;33883 B16320.5;36114 B16320.6;39883 B16320.7;40311 B16320.8;38781 B16320.73;39761 B16320.10;40181 B16320.11;40805 B16320.12;44263 B16320.13;44550 B16320.14;44666 B16320.15;44745 B16320.16;39622 B16320.17;41759 B16320.18;45362 B16320.72;45591 B16320.20;42394 B16320.21;43032 B16320.22;46283 B16320.23;46346 B16320.24;46487 B16320.74;46547 B16320.63;46723 B16320.27;46823 B16320.64;46924 B16320.29;47012 B16320.30;47086 B16320.31;47148 B16320.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-352577) 67108864, degreeTerms% "14228 1;14231 -1;26934 -1;29618 -1;31887 -1;34351 -1;33883 -1;36114 -1;39883 -1;40311 -1;38781 -1;39761 -1;40181 -1;40805 -1;44263 -1;44550 -1;44666 -1;44745 -1;39622 -1;41759 -1;45362 -1;45591 -1;42394 -1;43032 -1;46283 -1;46346 -1;46487 -1;46547 -1;46723 -1;46823 -1;46924 -1;47012 -1;47086 -1;47148 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14228 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-562011) 67108864, degreeTerms% "14228 1;14230 -1;30819 -1;31615 -1;31982 -1;34568 -1;38781 -2;39761 -2;40181 -2;40805 -2;44263 -1;44550 -1;44666 -1;44745 -1;44375 -1;45705 -1;45852 -1;46008 -1;46487 -2;46547 -2;46723 -2;46823 -2;46924 -1;47012 -1;47086 -1;47148 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14230 B16320.0;30819 B16320.49;31615 B16320.67;31982 B16320.51;34568 B16320.52;38781 B16320.73;39761 B16320.10;40181 B16320.11;40805 B16320.12;38781 B16320.79;39761 B16320.38;40181 B16320.39;40805 B16320.40;44263 B16320.13;44550 B16320.14;44666 B16320.15;44745 B16320.16;44375 B16320.53;45705 B16320.68;45852 B16320.55;46008 B16320.56;46487 B16320.74;46547 B16320.63;46723 B16320.27;46823 B16320.64;46487 B16320.80;46547 B16320.46;46723 B16320.47;46823 B16320.48;46924 B16320.29;47012 B16320.30;47086 B16320.31;47148 B16320.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14228 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-31273) 8388608, degreeTerms% "14228 1;14229 -1;37879 -1;38668 -1;44013 -1;45028 -1;39622 -2;41759 -2;45362 -2;45591 -2;42394 -1;43032 -1;46283 -1;46346 -1;44375 -1;45705 -1;45852 -1;46008 -1;46487 -2;46547 -2;46723 -2;46823 -2;46924 -1;47012 -1;47086 -1;47148 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14229 B16320.0;37879 B16320.57;38668 B16320.58;44013 B16320.59;45028 B16320.60;39622 B16320.17;41759 B16320.18;45362 B16320.72;45591 B16320.20;39622 B16320.41;41759 B16320.42;45362 B16320.88;45591 B16320.44;42394 B16320.21;43032 B16320.22;46283 B16320.23;46346 B16320.24;44375 B16320.53;45705 B16320.68;45852 B16320.55;46008 B16320.56;46487 B16320.74;46547 B16320.63;46723 B16320.27;46823 B16320.64;46487 B16320.80;46547 B16320.46;46723 B16320.47;46823 B16320.48;46924 B16320.29;47012 B16320.30;47086 B16320.31;47148 B16320.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14234 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1113681) 67108864, degreeTerms% "14234 1;14240 -1;23150 -1;24083 -1;29619 -1;34352 -1;29623 -1;34354 -1;36116 -1;40313 -1;31611 -1;34566 -1;39760 -1;40804 -1;39763 -1;40806 -1;44551 -1;44746 -1;38670 -1;45029 -1;41762 -1;45594 -1;41764 -1;45596 -1;43034 -1;46348 -1;45700 -1;46007 -1;46547 -1;46823 -1;46548 -1;46824 -1;47013 -1;47149 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14240 B16320.0;23150 B16320.61;24083 B16320.62;29619 B16320.2;34352 B16320.4;29623 B16320.34;34354 B16320.36;36116 B16320.6;40313 B16320.8;31611 B16320.67;34566 B16320.52;39760 B16320.10;40804 B16320.12;39763 B16320.38;40806 B16320.40;44551 B16320.14;44746 B16320.16;38670 B16320.58;45029 B16320.60;41762 B16320.18;45594 B16320.20;41764 B16320.42;45596 B16320.44;43034 B16320.22;46348 B16320.24;45700 B16320.68;46007 B16320.56;46547 B16320.26;46823 B16320.28;46548 B16320.69;46824 B16320.70;47013 B16320.30;47149 B16320.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14234 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1096343) 67108864, degreeTerms% "14234 1;14239 -1;23416 -1;24083 -1;31892 -1;34352 -1;31896 -1;34354 -1;39885 -1;40313 -1;31980 -1;34566 -1;40180 -1;40804 -1;40183 -1;40806 -1;44668 -1;44746 -1;44014 -1;45029 -1;45383 -1;45594 -1;45385 -1;45596 -1;46286 -1;46348 -1;45851 -1;46007 -1;46722 -1;46823 -1;46724 -1;46824 -1;47087 -1;47149 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14239 B16320.0;23416 B16320.65;24083 B16320.62;31892 B16320.71;34352 B16320.4;31896 B16320.35;34354 B16320.36;39885 B16320.7;40313 B16320.8;31980 B16320.51;34566 B16320.52;40180 B16320.11;40804 B16320.12;40183 B16320.39;40806 B16320.40;44668 B16320.15;44746 B16320.16;44014 B16320.59;45029 B16320.60;45383 B16320.19;45594 B16320.20;45385 B16320.43;45596 B16320.44;46286 B16320.23;46348 B16320.24;45851 B16320.55;46007 B16320.56;46722 B16320.27;46823 B16320.28;46724 B16320.47;46824 B16320.70;47087 B16320.31;47149 B16320.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14234 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-979497) 67108864, degreeTerms% "14234 1;14238 -1;26943 -1;29619 -1;31892 -1;34352 -1;33913 -1;36116 -1;39885 -1;40313 -1;38757 -1;39760 -1;40180 -1;40804 -1;44264 -1;44551 -1;44668 -1;44746 -1;39643 -1;41762 -1;45383 -1;45594 -1;42434 -1;43034 -1;46286 -1;46348 -1;46459 -1;46547 -1;46722 -1;46823 -1;46925 -1;47013 -1;47087 -1;47149 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14238 B16320.0;26943 B16320.1;29619 B16320.2;31892 B16320.71;34352 B16320.4;33913 B16320.5;36116 B16320.6;39885 B16320.7;40313 B16320.8;38757 B16320.73;39760 B16320.10;40180 B16320.11;40804 B16320.12;44264 B16320.13;44551 B16320.14;44668 B16320.15;44746 B16320.16;39643 B16320.17;41762 B16320.18;45383 B16320.19;45594 B16320.20;42434 B16320.21;43034 B16320.22;46286 B16320.23;46348 B16320.24;46459 B16320.74;46547 B16320.26;46722 B16320.27;46823 B16320.28;46925 B16320.29;47013 B16320.30;47087 B16320.31;47149 B16320.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14234 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-689149) 67108864, degreeTerms% "14234 1;14237 -1;26976 -1;29623 -1;31896 -1;34354 -1;33913 -1;36116 -1;39885 -1;40313 -1;38788 -1;39763 -1;40183 -1;40806 -1;44264 -1;44551 -1;44668 -1;44746 -1;39667 -1;41764 -1;45385 -1;45596 -1;42434 -1;43034 -1;46286 -1;46348 -1;46498 -1;46548 -1;46724 -1;46824 -1;46925 -1;47013 -1;47087 -1;47149 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14237 B16320.0;26976 B16320.33;29623 B16320.34;31896 B16320.35;34354 B16320.36;33913 B16320.5;36116 B16320.6;39885 B16320.7;40313 B16320.8;38788 B16320.37;39763 B16320.38;40183 B16320.39;40806 B16320.40;44264 B16320.13;44551 B16320.14;44668 B16320.15;44746 B16320.16;39667 B16320.41;41764 B16320.42;45385 B16320.43;45596 B16320.44;42434 B16320.21;43034 B16320.22;46286 B16320.23;46348 B16320.24;46498 B16320.45;46548 B16320.69;46724 B16320.47;46824 B16320.70;46925 B16320.29;47013 B16320.30;47087 B16320.31;47149 B16320.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14234 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-378691) 67108864, degreeTerms% "14234 1;14236 -1;30791 -1;31611 -1;31980 -1;34566 -1;38757 -1;39760 -1;40180 -1;40804 -1;38788 -1;39763 -1;40183 -1;40806 -1;44264 -1;44551 -1;44668 -1;44746 -1;44352 -1;45700 -1;45851 -1;46007 -1;46459 -1;46547 -1;46722 -1;46823 -1;46498 -1;46548 -1;46724 -1;46824 -1;46925 -1;47013 -1;47087 -1;47149 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14236 B16320.0;30791 B16320.49;31611 B16320.67;31980 B16320.51;34566 B16320.52;38757 B16320.73;39760 B16320.10;40180 B16320.11;40804 B16320.12;38788 B16320.37;39763 B16320.38;40183 B16320.39;40806 B16320.40;44264 B16320.13;44551 B16320.14;44668 B16320.15;44746 B16320.16;44352 B16320.53;45700 B16320.68;45851 B16320.55;46007 B16320.56;46459 B16320.74;46547 B16320.26;46722 B16320.27;46823 B16320.28;46498 B16320.45;46548 B16320.69;46724 B16320.47;46824 B16320.70;46925 B16320.29;47013 B16320.30;47087 B16320.31;47149 B16320.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14234 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-853339) 67108864, degreeTerms% "14234 1;14235 -1;37881 -1;38670 -1;44014 -1;45029 -1;39643 -1;41762 -1;45383 -1;45594 -1;39667 -1;41764 -1;45385 -1;45596 -1;42434 -1;43034 -1;46286 -1;46348 -1;44352 -1;45700 -1;45851 -1;46007 -1;46459 -1;46547 -1;46722 -1;46823 -1;46498 -1;46548 -1;46724 -1;46824 -1;46925 -1;47013 -1;47087 -1;47149 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14235 B16320.0;37881 B16320.57;38670 B16320.58;44014 B16320.59;45029 B16320.60;39643 B16320.17;41762 B16320.18;45383 B16320.19;45594 B16320.20;39667 B16320.41;41764 B16320.42;45385 B16320.43;45596 B16320.44;42434 B16320.21;43034 B16320.22;46286 B16320.23;46348 B16320.24;44352 B16320.53;45700 B16320.68;45851 B16320.55;46007 B16320.56;46459 B16320.74;46547 B16320.26;46722 B16320.27;46823 B16320.28;46498 B16320.45;46548 B16320.69;46724 B16320.47;46824 B16320.70;46925 B16320.29;47013 B16320.30;47087 B16320.31;47149 B16320.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14241 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-432595) 16777216, degreeTerms% "14241 1;14247 -1;23156 -1;24084 -1;29632 -1;34355 -1;29654 -1;34363 -1;36129 -1;40314 -1;31616 -1;34569 -1;39765 -1;40807 -1;39773 -1;40813 -1;44553 -1;44747 -1;38716 -1;45052 -1;41805 -1;45609 -1;41823 -1;45613 -1;43054 -1;46356 -1;45713 -1;46016 -1;46549 -1;46831 -1;46558 -1;46840 -1;47035 -1;47150 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14247 B16320.0;23156 B16320.61;24084 B16320.62;29632 B16320.2;34355 B16320.4;29654 B16320.34;34363 B16320.36;36129 B16320.6;40314 B16320.8;31616 B16320.50;34569 B16320.52;39765 B16320.10;40807 B16320.12;39773 B16320.38;40813 B16320.40;44553 B16320.14;44747 B16320.16;38716 B16320.58;45052 B16320.60;41805 B16320.18;45609 B16320.83;41823 B16320.42;45613 B16320.84;43054 B16320.22;46356 B16320.24;45713 B16320.54;46016 B16320.56;46549 B16320.26;46831 B16320.28;46558 B16320.69;46840 B16320.70;47035 B16320.30;47150 B16320.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14241 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-343339) 16777216, degreeTerms% "14241 1;14246 -1;23379 -1;24084 -1;31847 -1;34355 -1;31860 -1;34363 -1;39861 -1;40314 -1;31939 -1;34569 -1;40109 -1;40807 -1;40122 -1;40813 -1;44642 -1;44747 -1;43991 -1;45052 -1;45369 -1;45609 -1;45396 -1;45613 -1;46305 -1;46356 -1;45860 -1;46016 -1;46735 -1;46831 -1;46744 -1;46840 -1;47088 -1;47150 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14246 B16320.0;23379 B16320.65;24084 B16320.62;31847 B16320.71;34355 B16320.4;31860 B16320.35;34363 B16320.36;39861 B16320.86;40314 B16320.8;31939 B16320.51;34569 B16320.52;40109 B16320.11;40807 B16320.12;40122 B16320.39;40813 B16320.40;44642 B16320.87;44747 B16320.16;43991 B16320.59;45052 B16320.60;45369 B16320.72;45609 B16320.83;45396 B16320.43;45613 B16320.84;46305 B16320.23;46356 B16320.24;45860 B16320.55;46016 B16320.56;46735 B16320.27;46831 B16320.28;46744 B16320.47;46840 B16320.70;47088 B16320.31;47150 B16320.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14241 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1382227) 67108864, degreeTerms% "14241 1;14245 -1;26917 -1;29632 -1;31847 -1;34355 -1;33898 -1;36129 -1;39861 -1;40314 -1;38766 -1;39765 -1;40109 -1;40807 -1;44267 -1;44553 -1;44642 -1;44747 -1;39630 -1;41805 -1;45369 -1;45609 -1;42412 -1;43054 -1;46305 -1;46356 -1;46472 -1;46549 -1;46735 -1;46831 -1;46947 -1;47035 -1;47088 -1;47150 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14245 B16320.0;26917 B16320.1;29632 B16320.2;31847 B16320.71;34355 B16320.4;33898 B16320.5;36129 B16320.6;39861 B16320.86;40314 B16320.8;38766 B16320.73;39765 B16320.10;40109 B16320.11;40807 B16320.12;44267 B16320.13;44553 B16320.14;44642 B16320.87;44747 B16320.16;39630 B16320.17;41805 B16320.18;45369 B16320.72;45609 B16320.83;42412 B16320.21;43054 B16320.22;46305 B16320.23;46356 B16320.24;46472 B16320.74;46549 B16320.26;46735 B16320.27;46831 B16320.28;46947 B16320.29;47035 B16320.30;47088 B16320.31;47150 B16320.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14241 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1133239) 67108864, degreeTerms% "14241 1;14244 -1;26977 -1;29654 -1;31860 -1;34363 -1;33898 -1;36129 -1;39861 -1;40314 -1;38790 -1;39773 -1;40122 -1;40813 -1;44267 -1;44553 -1;44642 -1;44747 -1;39693 -1;41823 -1;45396 -1;45613 -1;42412 -1;43054 -1;46305 -1;46356 -1;46499 -1;46558 -1;46744 -1;46840 -1;46947 -1;47035 -1;47088 -1;47150 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14244 B16320.0;26977 B16320.33;29654 B16320.34;31860 B16320.35;34363 B16320.36;33898 B16320.5;36129 B16320.6;39861 B16320.86;40314 B16320.8;38790 B16320.37;39773 B16320.38;40122 B16320.39;40813 B16320.40;44267 B16320.13;44553 B16320.14;44642 B16320.87;44747 B16320.16;39693 B16320.41;41823 B16320.42;45396 B16320.43;45613 B16320.84;42412 B16320.21;43054 B16320.22;46305 B16320.23;46356 B16320.24;46499 B16320.45;46558 B16320.69;46744 B16320.47;46840 B16320.70;46947 B16320.29;47035 B16320.30;47088 B16320.31;47150 B16320.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16432
end
