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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941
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

/- ENReplay.Batches.Degree.B0256 -/
section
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
end

/- ENReplay.Batches.Degree.B0257 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows16448

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14241 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1072445) 67108864, degreeTerms% "14241 1;14243 -1;30820 -1;31616 -1;31939 -1;34569 -1;38766 -1;39765 -1;40109 -1;40807 -1;38790 -1;39773 -1;40122 -1;40813 -1;44267 -1;44553 -1;44642 -1;44747 -1;44396 -1;45713 -1;45860 -1;46016 -1;46472 -1;46549 -1;46735 -1;46831 -1;46499 -1;46558 -1;46744 -1;46840 -1;46947 -1;47035 -1;47088 -1;47150 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14243 B16320.0;30820 B16320.49;31616 B16320.50;31939 B16320.51;34569 B16320.52;38766 B16320.73;39765 B16320.10;40109 B16320.11;40807 B16320.12;38790 B16320.37;39773 B16320.38;40122 B16320.39;40813 B16320.40;44267 B16320.13;44553 B16320.14;44642 B16320.87;44747 B16320.16;44396 B16320.53;45713 B16320.54;45860 B16320.55;46016 B16320.56;46472 B16320.74;46549 B16320.26;46735 B16320.27;46831 B16320.28;46499 B16320.45;46558 B16320.69;46744 B16320.47;46840 B16320.70;46947 B16320.29;47035 B16320.30;47088 B16320.31;47150 B16320.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14241 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1330645) 67108864, degreeTerms% "14241 1;14242 -1;37918 -1;38716 -1;43991 -1;45052 -1;39630 -1;41805 -1;45369 -1;45609 -1;39693 -1;41823 -1;45396 -1;45613 -1;42412 -1;43054 -1;46305 -1;46356 -1;44396 -1;45713 -1;45860 -1;46016 -1;46472 -1;46549 -1;46735 -1;46831 -1;46499 -1;46558 -1;46744 -1;46840 -1;46947 -1;47035 -1;47088 -1;47150 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14242 B16320.0;37918 B16320.57;38716 B16320.58;43991 B16320.59;45052 B16320.60;39630 B16320.17;41805 B16320.18;45369 B16320.72;45609 B16320.83;39693 B16320.41;41823 B16320.42;45396 B16320.43;45613 B16320.84;42412 B16320.21;43054 B16320.22;46305 B16320.23;46356 B16320.24;44396 B16320.53;45713 B16320.54;45860 B16320.55;46016 B16320.56;46472 B16320.74;46549 B16320.26;46735 B16320.27;46831 B16320.28;46499 B16320.45;46558 B16320.69;46744 B16320.47;46840 B16320.70;46947 B16320.29;47035 B16320.30;47088 B16320.31;47150 B16320.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14248 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1947467) 67108864, degreeTerms% "14248 1;14253 -1;23157 -1;24085 -1;29636 -2;34356 -2;36131 -1;40315 -1;31617 -1;34570 -1;39766 -2;40808 -2;44554 -1;44748 -1;38718 -1;45053 -1;41808 -2;45610 -2;43057 -1;46357 -1;45714 -1;46017 -1;46550 -2;46832 -2;47036 -1;47151 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14253 B16320.0;23157 B16320.61;24085 B16320.62;29636 B16320.2;34356 B16320.4;29636 B16320.34;34356 B16320.36;36131 B16320.6;40315 B16320.8;31617 B16320.50;34570 B16320.52;39766 B16320.10;40808 B16320.12;39766 B16320.38;40808 B16320.40;44554 B16320.14;44748 B16320.16;38718 B16320.58;45053 B16320.60;41808 B16320.18;45610 B16320.83;41808 B16320.42;45610 B16320.84;43057 B16320.22;46357 B16320.85;45714 B16320.54;46017 B16320.56;46550 B16320.26;46832 B16320.28;46550 B16320.69;46832 B16320.70;47036 B16320.30;47151 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14248 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-678289) 33554432, degreeTerms% "14248 1;14252 -1;23380 -1;24085 -1;31849 -2;34356 -2;39862 -1;40315 -1;31940 -1;34570 -1;40110 -2;40808 -2;44643 -1;44748 -1;43992 -1;45053 -1;45375 -2;45610 -2;46308 -1;46357 -1;45861 -1;46017 -1;46736 -2;46832 -2;47089 -1;47151 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14252 B16320.0;23380 B16320.65;24085 B16320.62;31849 B16320.71;34356 B16320.4;31849 B16320.76;34356 B16320.36;39862 B16320.86;40315 B16320.8;31940 B16320.51;34570 B16320.52;40110 B16320.11;40808 B16320.12;40110 B16320.39;40808 B16320.40;44643 B16320.87;44748 B16320.16;43992 B16320.59;45053 B16320.60;45375 B16320.72;45610 B16320.83;45375 B16320.88;45610 B16320.84;46308 B16320.23;46357 B16320.85;45861 B16320.55;46017 B16320.56;46736 B16320.27;46832 B16320.28;46736 B16320.47;46832 B16320.70;47089 B16320.31;47151 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14248 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-873807) 33554432, degreeTerms% "14248 1;14251 -1;26925 -1;29636 -1;31849 -1;34356 -1;33901 -1;36131 -1;39862 -1;40315 -1;38774 -1;39766 -1;40110 -1;40808 -1;44268 -1;44554 -1;44643 -1;44748 -1;39639 -1;41808 -1;45375 -1;45610 -1;42415 -1;43057 -1;46308 -1;46357 -1;46482 -1;46550 -1;46736 -1;46832 -1;46948 -1;47036 -1;47089 -1;47151 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14251 B16320.66;26925 B16320.1;29636 B16320.2;31849 B16320.71;34356 B16320.4;33901 B16320.5;36131 B16320.6;39862 B16320.86;40315 B16320.8;38774 B16320.73;39766 B16320.10;40110 B16320.11;40808 B16320.12;44268 B16320.13;44554 B16320.14;44643 B16320.87;44748 B16320.16;39639 B16320.17;41808 B16320.18;45375 B16320.72;45610 B16320.83;42415 B16320.21;43057 B16320.22;46308 B16320.23;46357 B16320.85;46482 B16320.74;46550 B16320.26;46736 B16320.27;46832 B16320.28;46948 B16320.29;47036 B16320.30;47089 B16320.31;47151 B16320.32"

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

noncomputable def row5 : WeightedRow := ⟨mkRat (-873807) 33554432, degreeTerms% "14248 1;14251 -1;26925 -1;29636 -1;31849 -1;34356 -1;33901 -1;36131 -1;39862 -1;40315 -1;38774 -1;39766 -1;40110 -1;40808 -1;44268 -1;44554 -1;44643 -1;44748 -1;39639 -1;41808 -1;45375 -1;45610 -1;42415 -1;43057 -1;46308 -1;46357 -1;46482 -1;46550 -1;46736 -1;46832 -1;46948 -1;47036 -1;47089 -1;47151 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14248 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-6375) 262144, degreeTerms% "14248 1;14250 -1;30821 -1;31617 -1;31940 -1;34570 -1;38774 -2;39766 -2;40110 -2;40808 -2;44268 -1;44554 -1;44643 -1;44748 -1;44397 -1;45714 -1;45861 -1;46017 -1;46482 -2;46550 -2;46736 -2;46832 -2;46948 -1;47036 -1;47089 -1;47151 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14250 B16320.0;30821 B16320.49;31617 B16320.50;31940 B16320.51;34570 B16320.52;38774 B16320.73;39766 B16320.10;40110 B16320.11;40808 B16320.12;38774 B16320.79;39766 B16320.38;40110 B16320.39;40808 B16320.40;44268 B16320.13;44554 B16320.14;44643 B16320.87;44748 B16320.16;44397 B16320.53;45714 B16320.54;45861 B16320.55;46017 B16320.56;46482 B16320.74;46550 B16320.26;46736 B16320.27;46832 B16320.28;46482 B16320.80;46550 B16320.69;46736 B16320.47;46832 B16320.70;46948 B16320.29;47036 B16320.30;47089 B16320.31;47151 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14248 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1494107) 67108864, degreeTerms% "14248 1;14249 -1;37920 -1;38718 -1;43992 -1;45053 -1;39639 -2;41808 -2;45375 -2;45610 -2;42415 -1;43057 -1;46308 -1;46357 -1;44397 -1;45714 -1;45861 -1;46017 -1;46482 -2;46550 -2;46736 -2;46832 -2;46948 -1;47036 -1;47089 -1;47151 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14249 B16320.0;37920 B16320.57;38718 B16320.58;43992 B16320.59;45053 B16320.60;39639 B16320.17;41808 B16320.18;45375 B16320.72;45610 B16320.83;39639 B16320.41;41808 B16320.42;45375 B16320.88;45610 B16320.84;42415 B16320.21;43057 B16320.22;46308 B16320.23;46357 B16320.85;44397 B16320.53;45714 B16320.54;45861 B16320.55;46017 B16320.56;46482 B16320.74;46550 B16320.26;46736 B16320.27;46832 B16320.28;46482 B16320.80;46550 B16320.69;46736 B16320.47;46832 B16320.70;46948 B16320.29;47036 B16320.30;47089 B16320.31;47151 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14254 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-511575) 33554432, degreeTerms% "14254 1;14260 -1;23158 -1;24086 -1;29637 -1;34358 -1;29655 -1;34365 -1;36133 -1;40317 -1;31618 -1;34572 -1;39767 -1;40809 -1;39774 -1;40815 -1;44555 -1;44749 -1;38707 -1;45047 -1;41810 -1;45611 -1;41825 -1;45614 -1;43060 -1;46358 -1;45715 -1;46018 -1;46551 -1;46833 -1;46559 -1;46841 -1;47037 -1;47152 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14260 B16320.0;23158 B16320.61;24086 B16320.62;29637 B16320.2;34358 B16320.4;29655 B16320.34;34365 B16320.36;36133 B16320.6;40317 B16320.8;31618 B16320.50;34572 B16320.52;39767 B16320.10;40809 B16320.12;39774 B16320.38;40815 B16320.40;44555 B16320.14;44749 B16320.16;38707 B16320.58;45047 B16320.60;41810 B16320.18;45611 B16320.83;41825 B16320.42;45614 B16320.84;43060 B16320.22;46358 B16320.85;45715 B16320.54;46018 B16320.56;46551 B16320.26;46833 B16320.28;46559 B16320.69;46841 B16320.70;47037 B16320.30;47152 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14254 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-779041) 67108864, degreeTerms% "14254 1;14259 -1;23381 -1;24086 -1;31850 -1;34358 -1;31861 -1;34365 -1;39864 -1;40317 -1;31942 -1;34572 -1;40112 -1;40809 -1;40124 -1;40815 -1;44645 -1;44749 -1;43974 -1;45047 -1;45377 -1;45611 -1;45398 -1;45614 -1;46312 -1;46358 -1;45862 -1;46018 -1;46737 -1;46833 -1;46745 -1;46841 -1;47090 -1;47152 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14259 B16320.0;23381 B16320.65;24086 B16320.62;31850 B16320.71;34358 B16320.4;31861 B16320.76;34365 B16320.36;39864 B16320.86;40317 B16320.8;31942 B16320.51;34572 B16320.52;40112 B16320.11;40809 B16320.12;40124 B16320.39;40815 B16320.40;44645 B16320.87;44749 B16320.16;43974 B16320.59;45047 B16320.60;45377 B16320.72;45611 B16320.83;45398 B16320.88;45614 B16320.84;46312 B16320.23;46358 B16320.85;45862 B16320.55;46018 B16320.56;46737 B16320.27;46833 B16320.28;46745 B16320.47;46841 B16320.70;47090 B16320.31;47152 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14254 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-367979) 33554432, degreeTerms% "14254 1;14258 -1;26926 -1;29637 -1;31850 -1;34358 -1;33907 -1;36133 -1;39864 -1;40317 -1;38775 -1;39767 -1;40112 -1;40809 -1;44269 -1;44555 -1;44645 -1;44749 -1;39634 -1;41810 -1;45377 -1;45611 -1;42421 -1;43060 -1;46312 -1;46358 -1;46479 -1;46551 -1;46737 -1;46833 -1;46949 -1;47037 -1;47090 -1;47152 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14258 B16320.0;26926 B16320.1;29637 B16320.2;31850 B16320.71;34358 B16320.4;33907 B16320.5;36133 B16320.6;39864 B16320.86;40317 B16320.8;38775 B16320.73;39767 B16320.10;40112 B16320.11;40809 B16320.12;44269 B16320.13;44555 B16320.14;44645 B16320.87;44749 B16320.16;39634 B16320.17;41810 B16320.18;45377 B16320.72;45611 B16320.83;42421 B16320.21;43060 B16320.22;46312 B16320.23;46358 B16320.85;46479 B16320.74;46551 B16320.26;46737 B16320.27;46833 B16320.28;46949 B16320.29;47037 B16320.30;47090 B16320.31;47152 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14254 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-276045) 33554432, degreeTerms% "14254 1;14257 -1;26978 -1;29655 -1;31861 -1;34365 -1;33907 -1;36133 -1;39864 -1;40317 -1;38791 -1;39774 -1;40124 -1;40815 -1;44269 -1;44555 -1;44645 -1;44749 -1;39673 -1;41825 -1;45398 -1;45614 -1;42421 -1;43060 -1;46312 -1;46358 -1;46500 -1;46559 -1;46745 -1;46841 -1;46949 -1;47037 -1;47090 -1;47152 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14257 B16320.0;26978 B16320.33;29655 B16320.34;31861 B16320.76;34365 B16320.36;33907 B16320.5;36133 B16320.6;39864 B16320.86;40317 B16320.8;38791 B16320.37;39774 B16320.38;40124 B16320.39;40815 B16320.40;44269 B16320.13;44555 B16320.14;44645 B16320.87;44749 B16320.16;39673 B16320.41;41825 B16320.42;45398 B16320.88;45614 B16320.84;42421 B16320.21;43060 B16320.22;46312 B16320.23;46358 B16320.85;46500 B16320.45;46559 B16320.69;46745 B16320.47;46841 B16320.70;46949 B16320.29;47037 B16320.30;47090 B16320.31;47152 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14254 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1050655) 67108864, degreeTerms% "14254 1;14256 -1;30822 -1;31618 -1;31942 -1;34572 -1;38775 -1;39767 -1;40112 -1;40809 -1;38791 -1;39774 -1;40124 -1;40815 -1;44269 -1;44555 -1;44645 -1;44749 -1;44380 -1;45715 -1;45862 -1;46018 -1;46479 -1;46551 -1;46737 -1;46833 -1;46500 -1;46559 -1;46745 -1;46841 -1;46949 -1;47037 -1;47090 -1;47152 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14256 B16320.0;30822 B16320.49;31618 B16320.50;31942 B16320.51;34572 B16320.52;38775 B16320.73;39767 B16320.10;40112 B16320.11;40809 B16320.12;38791 B16320.37;39774 B16320.38;40124 B16320.39;40815 B16320.40;44269 B16320.13;44555 B16320.14;44645 B16320.87;44749 B16320.16;44380 B16320.53;45715 B16320.54;45862 B16320.55;46018 B16320.56;46479 B16320.74;46551 B16320.26;46737 B16320.27;46833 B16320.28;46500 B16320.45;46559 B16320.69;46745 B16320.47;46841 B16320.70;46949 B16320.29;47037 B16320.30;47090 B16320.31;47152 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14254 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-115155) 8388608, degreeTerms% "14254 1;14255 -1;37888 -1;38707 -1;43974 -1;45047 -1;39634 -1;41810 -1;45377 -1;45611 -1;39673 -1;41825 -1;45398 -1;45614 -1;42421 -1;43060 -1;46312 -1;46358 -1;44380 -1;45715 -1;45862 -1;46018 -1;46479 -1;46551 -1;46737 -1;46833 -1;46500 -1;46559 -1;46745 -1;46841 -1;46949 -1;47037 -1;47090 -1;47152 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14255 B16320.0;37888 B16320.57;38707 B16320.58;43974 B16320.59;45047 B16320.60;39634 B16320.17;41810 B16320.18;45377 B16320.72;45611 B16320.83;39673 B16320.41;41825 B16320.42;45398 B16320.88;45614 B16320.84;42421 B16320.21;43060 B16320.22;46312 B16320.23;46358 B16320.85;44380 B16320.53;45715 B16320.54;45862 B16320.55;46018 B16320.56;46479 B16320.74;46551 B16320.26;46737 B16320.27;46833 B16320.28;46500 B16320.45;46559 B16320.69;46745 B16320.47;46841 B16320.70;46949 B16320.29;47037 B16320.30;47090 B16320.31;47152 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14261 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1418589) 67108864, degreeTerms% "14261 1;14267 -1;23159 -1;24087 -1;29633 -1;34359 -1;29642 -1;34366 -1;36126 -1;40318 -1;31622 -1;34576 -1;39769 -1;40811 -1;39776 -1;40817 -1;44556 -1;44750 -1;38714 -1;45055 -1;41798 -1;45601 -1;41801 -1;45604 -1;43051 -1;46352 -1;45720 -1;46023 -1;46556 -1;46838 -1;46563 -1;46845 -1;47038 -1;47153 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14267 B16320.0;23159 B16320.61;24087 B16320.62;29633 B16320.2;34359 B16320.4;29642 B16320.34;34366 B16320.36;36126 B16320.6;40318 B16320.8;31622 B16320.50;34576 B16320.52;39769 B16320.10;40811 B16320.12;39776 B16320.38;40817 B16320.40;44556 B16320.14;44750 B16320.16;38714 B16320.58;45055 B16320.60;41798 B16320.18;45601 B16320.20;41801 B16320.42;45604 B16320.44;43051 B16320.22;46352 B16320.24;45720 B16320.54;46023 B16320.56;46556 B16320.26;46838 B16320.28;46563 B16320.69;46845 B16320.70;47038 B16320.30;47153 B16320.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14261 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1347563) 67108864, degreeTerms% "14261 1;14266 -1;23387 -1;24087 -1;31853 -1;34359 -1;31863 -1;34366 -1;39869 -1;40318 -1;31950 -1;34576 -1;40118 -1;40811 -1;40130 -1;40817 -1;44650 -1;44750 -1;43999 -1;45055 -1;45357 -1;45601 -1;45364 -1;45604 -1;46299 -1;46352 -1;45867 -1;46023 -1;46742 -1;46838 -1;46750 -1;46845 -1;47091 -1;47153 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14266 B16320.0;23387 B16320.65;24087 B16320.62;31853 B16320.71;34359 B16320.4;31863 B16320.76;34366 B16320.36;39869 B16320.86;40318 B16320.8;31950 B16320.51;34576 B16320.52;40118 B16320.11;40811 B16320.12;40130 B16320.39;40817 B16320.40;44650 B16320.87;44750 B16320.16;43999 B16320.59;45055 B16320.60;45357 B16320.72;45601 B16320.20;45364 B16320.88;45604 B16320.44;46299 B16320.23;46352 B16320.24;45867 B16320.55;46023 B16320.56;46742 B16320.27;46838 B16320.28;46750 B16320.47;46845 B16320.70;47091 B16320.31;47153 B16320.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16448
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16464

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14261 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-790491) 33554432, degreeTerms% "14261 1;14265 -1;26918 -1;29633 -1;31853 -1;34359 -1;33879 -1;36126 -1;39869 -1;40318 -1;38767 -1;39769 -1;40118 -1;40811 -1;44270 -1;44556 -1;44650 -1;44750 -1;39619 -1;41798 -1;45357 -1;45601 -1;42391 -1;43051 -1;46299 -1;46352 -1;46473 -1;46556 -1;46742 -1;46838 -1;46950 -1;47038 -1;47091 -1;47153 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14265 B16320.0;26918 B16320.1;29633 B16320.2;31853 B16320.71;34359 B16320.4;33879 B16320.5;36126 B16320.6;39869 B16320.86;40318 B16320.8;38767 B16320.73;39769 B16320.10;40118 B16320.11;40811 B16320.12;44270 B16320.13;44556 B16320.14;44650 B16320.87;44750 B16320.16;39619 B16320.17;41798 B16320.18;45357 B16320.72;45601 B16320.20;42391 B16320.21;43051 B16320.22;46299 B16320.23;46352 B16320.24;46473 B16320.74;46556 B16320.26;46742 B16320.27;46838 B16320.28;46950 B16320.29;47038 B16320.30;47091 B16320.31;47153 B16320.32"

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

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14261 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1316161) 67108864, degreeTerms% "14261 1;14264 -1;26935 -1;29642 -1;31863 -1;34366 -1;33879 -1;36126 -1;39869 -1;40318 -1;38782 -1;39776 -1;40130 -1;40817 -1;44270 -1;44556 -1;44650 -1;44750 -1;39628 -1;41801 -1;45364 -1;45604 -1;42391 -1;43051 -1;46299 -1;46352 -1;46491 -1;46563 -1;46750 -1;46845 -1;46950 -1;47038 -1;47091 -1;47153 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14264 B16320.0;26935 B16320.33;29642 B16320.34;31863 B16320.76;34366 B16320.36;33879 B16320.5;36126 B16320.6;39869 B16320.86;40318 B16320.8;38782 B16320.79;39776 B16320.38;40130 B16320.39;40817 B16320.40;44270 B16320.13;44556 B16320.14;44650 B16320.87;44750 B16320.16;39628 B16320.41;41801 B16320.42;45364 B16320.88;45604 B16320.44;42391 B16320.21;43051 B16320.22;46299 B16320.23;46352 B16320.24;46491 B16320.80;46563 B16320.69;46750 B16320.47;46845 B16320.70;46950 B16320.29;47038 B16320.30;47091 B16320.31;47153 B16320.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14261 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1441305) 67108864, degreeTerms% "14261 1;14263 -1;30823 -1;31622 -1;31950 -1;34576 -1;38767 -1;39769 -1;40118 -1;40811 -1;38782 -1;39776 -1;40130 -1;40817 -1;44270 -1;44556 -1;44650 -1;44750 -1;44398 -1;45720 -1;45867 -1;46023 -1;46473 -1;46556 -1;46742 -1;46838 -1;46491 -1;46563 -1;46750 -1;46845 -1;46950 -1;47038 -1;47091 -1;47153 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14263 B16320.0;30823 B16320.49;31622 B16320.50;31950 B16320.51;34576 B16320.52;38767 B16320.73;39769 B16320.10;40118 B16320.11;40811 B16320.12;38782 B16320.79;39776 B16320.38;40130 B16320.39;40817 B16320.40;44270 B16320.13;44556 B16320.14;44650 B16320.87;44750 B16320.16;44398 B16320.53;45720 B16320.54;45867 B16320.55;46023 B16320.56;46473 B16320.74;46556 B16320.26;46742 B16320.27;46838 B16320.28;46491 B16320.80;46563 B16320.69;46750 B16320.47;46845 B16320.70;46950 B16320.29;47038 B16320.30;47091 B16320.31;47153 B16320.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14261 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1123675) 67108864, degreeTerms% "14261 1;14262 -1;37916 -1;38714 -1;43999 -1;45055 -1;39619 -1;41798 -1;45357 -1;45601 -1;39628 -1;41801 -1;45364 -1;45604 -1;42391 -1;43051 -1;46299 -1;46352 -1;44398 -1;45720 -1;45867 -1;46023 -1;46473 -1;46556 -1;46742 -1;46838 -1;46491 -1;46563 -1;46750 -1;46845 -1;46950 -1;47038 -1;47091 -1;47153 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14262 B16320.0;37916 B16320.57;38714 B16320.58;43999 B16320.59;45055 B16320.60;39619 B16320.17;41798 B16320.18;45357 B16320.72;45601 B16320.20;39628 B16320.41;41801 B16320.42;45364 B16320.88;45604 B16320.44;42391 B16320.21;43051 B16320.22;46299 B16320.23;46352 B16320.24;44398 B16320.53;45720 B16320.54;45867 B16320.55;46023 B16320.56;46473 B16320.74;46556 B16320.26;46742 B16320.27;46838 B16320.28;46491 B16320.80;46563 B16320.69;46750 B16320.47;46845 B16320.70;46950 B16320.29;47038 B16320.30;47091 B16320.31;47153 B16320.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14268 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-263117) 33554432, degreeTerms% "14268 1;14274 -1;23160 -1;24088 -1;29634 -1;34360 -1;29656 -1;34369 -1;36130 -1;40320 -1;31619 -1;34573 -1;39768 -1;40810 -1;39778 -1;40819 -1;44557 -1;44751 -1;38717 -1;45056 -1;41807 -1;45611 -1;41824 -1;45618 -1;43056 -1;46358 -1;45718 -1;46021 -1;46555 -1;46837 -1;46564 -1;46846 -1;47039 -1;47154 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14274 B16320.0;23160 B16320.61;24088 B16320.62;29634 B16320.2;34360 B16320.4;29656 B16320.34;34369 B16320.36;36130 B16320.6;40320 B16320.8;31619 B16320.50;34573 B16320.52;39768 B16320.10;40810 B16320.12;39778 B16320.38;40819 B16320.40;44557 B16320.14;44751 B16320.16;38717 B16320.58;45056 B16320.60;41807 B16320.18;45611 B16320.20;41824 B16320.42;45618 B16320.84;43056 B16320.22;46358 B16320.24;45718 B16320.54;46021 B16320.56;46555 B16320.26;46837 B16320.28;46564 B16320.69;46846 B16320.70;47039 B16320.30;47154 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14268 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-559487) 67108864, degreeTerms% "14268 1;14273 -1;23388 -1;24088 -1;31854 -1;34360 -1;31866 -1;34369 -1;39870 -1;40320 -1;31947 -1;34573 -1;40117 -1;40810 -1;40132 -1;40819 -1;44651 -1;44751 -1;44000 -1;45056 -1;45371 -1;45611 -1;45397 -1;45618 -1;46307 -1;46358 -1;45865 -1;46021 -1;46741 -1;46837 -1;46751 -1;46846 -1;47092 -1;47154 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14273 B16320.0;23388 B16320.65;24088 B16320.62;31854 B16320.71;34360 B16320.4;31866 B16320.35;34369 B16320.36;39870 B16320.86;40320 B16320.8;31947 B16320.51;34573 B16320.52;40117 B16320.11;40810 B16320.12;40132 B16320.39;40819 B16320.40;44651 B16320.87;44751 B16320.16;44000 B16320.59;45056 B16320.60;45371 B16320.72;45611 B16320.20;45397 B16320.43;45618 B16320.84;46307 B16320.23;46358 B16320.24;45865 B16320.55;46021 B16320.56;46741 B16320.27;46837 B16320.28;46751 B16320.47;46846 B16320.70;47092 B16320.31;47154 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14268 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-765343) 67108864, degreeTerms% "14268 1;14272 -1;26919 -1;29634 -1;31854 -1;34360 -1;33899 -1;36130 -1;39870 -1;40320 -1;38749 -1;39768 -1;40117 -1;40810 -1;44271 -1;44557 -1;44651 -1;44751 -1;39631 -1;41807 -1;45371 -1;45611 -1;42414 -1;43056 -1;46307 -1;46358 -1;46453 -1;46555 -1;46741 -1;46837 -1;46951 -1;47039 -1;47092 -1;47154 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14272 B16320.0;26919 B16320.1;29634 B16320.2;31854 B16320.71;34360 B16320.4;33899 B16320.5;36130 B16320.6;39870 B16320.86;40320 B16320.8;38749 B16320.73;39768 B16320.10;40117 B16320.11;40810 B16320.12;44271 B16320.13;44557 B16320.14;44651 B16320.87;44751 B16320.16;39631 B16320.17;41807 B16320.18;45371 B16320.72;45611 B16320.20;42414 B16320.21;43056 B16320.22;46307 B16320.23;46358 B16320.24;46453 B16320.74;46555 B16320.26;46741 B16320.27;46837 B16320.28;46951 B16320.29;47039 B16320.30;47092 B16320.31;47154 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14268 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-737503) 67108864, degreeTerms% "14268 1;14271 -1;26979 -1;29656 -1;31866 -1;34369 -1;33899 -1;36130 -1;39870 -1;40320 -1;38792 -1;39778 -1;40132 -1;40819 -1;44271 -1;44557 -1;44651 -1;44751 -1;39694 -1;41824 -1;45397 -1;45618 -1;42414 -1;43056 -1;46307 -1;46358 -1;46503 -1;46564 -1;46751 -1;46846 -1;46951 -1;47039 -1;47092 -1;47154 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14271 B16320.0;26979 B16320.33;29656 B16320.34;31866 B16320.35;34369 B16320.36;33899 B16320.5;36130 B16320.6;39870 B16320.86;40320 B16320.8;38792 B16320.37;39778 B16320.38;40132 B16320.39;40819 B16320.40;44271 B16320.13;44557 B16320.14;44651 B16320.87;44751 B16320.16;39694 B16320.41;41824 B16320.42;45397 B16320.43;45618 B16320.84;42414 B16320.21;43056 B16320.22;46307 B16320.23;46358 B16320.24;46503 B16320.45;46564 B16320.69;46751 B16320.47;46846 B16320.70;46951 B16320.29;47039 B16320.30;47092 B16320.31;47154 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14268 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-683411) 67108864, degreeTerms% "14268 1;14270 -1;30792 -1;31619 -1;31947 -1;34573 -1;38749 -1;39768 -1;40117 -1;40810 -1;38792 -1;39778 -1;40132 -1;40819 -1;44271 -1;44557 -1;44651 -1;44751 -1;44358 -1;45718 -1;45865 -1;46021 -1;46453 -1;46555 -1;46741 -1;46837 -1;46503 -1;46564 -1;46751 -1;46846 -1;46951 -1;47039 -1;47092 -1;47154 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14270 B16320.0;30792 B16320.49;31619 B16320.50;31947 B16320.51;34573 B16320.52;38749 B16320.73;39768 B16320.10;40117 B16320.11;40810 B16320.12;38792 B16320.37;39778 B16320.38;40132 B16320.39;40819 B16320.40;44271 B16320.13;44557 B16320.14;44651 B16320.87;44751 B16320.16;44358 B16320.53;45718 B16320.54;45865 B16320.55;46021 B16320.56;46453 B16320.74;46555 B16320.26;46741 B16320.27;46837 B16320.28;46503 B16320.45;46564 B16320.69;46751 B16320.47;46846 B16320.70;46951 B16320.29;47039 B16320.30;47092 B16320.31;47154 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14268 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1139617) 67108864, degreeTerms% "14268 1;14269 -1;37919 -1;38717 -1;44000 -1;45056 -1;39631 -1;41807 -1;45371 -1;45611 -1;39694 -1;41824 -1;45397 -1;45618 -1;42414 -1;43056 -1;46307 -1;46358 -1;44358 -1;45718 -1;45865 -1;46021 -1;46453 -1;46555 -1;46741 -1;46837 -1;46503 -1;46564 -1;46751 -1;46846 -1;46951 -1;47039 -1;47092 -1;47154 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14269 B16320.0;37919 B16320.57;38717 B16320.58;44000 B16320.59;45056 B16320.60;39631 B16320.17;41807 B16320.18;45371 B16320.72;45611 B16320.20;39694 B16320.41;41824 B16320.42;45397 B16320.43;45618 B16320.84;42414 B16320.21;43056 B16320.22;46307 B16320.23;46358 B16320.24;44358 B16320.53;45718 B16320.54;45865 B16320.55;46021 B16320.56;46453 B16320.74;46555 B16320.26;46741 B16320.27;46837 B16320.28;46503 B16320.45;46564 B16320.69;46751 B16320.47;46846 B16320.70;46951 B16320.29;47039 B16320.30;47092 B16320.31;47154 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14275 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1156313) 67108864, degreeTerms% "14275 1;14281 -1;23161 -1;24089 -1;29638 -1;34362 -1;29647 -1;34367 -1;36132 -1;40322 -1;31620 -1;34574 -1;39771 -1;40812 -1;39775 -1;40816 -1;44558 -1;44753 -1;38719 -1;45057 -1;41809 -1;45612 -1;41819 -1;45617 -1;43059 -1;46360 -1;45719 -1;46022 -1;46557 -1;46839 -1;46562 -1;46844 -1;47040 -1;47155 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14281 B16320.0;23161 B16320.61;24089 B16320.62;29638 B16320.2;34362 B16320.4;29647 B16320.34;34367 B16320.36;36132 B16320.6;40322 B16320.8;31620 B16320.50;34574 B16320.52;39771 B16320.10;40812 B16320.12;39775 B16320.38;40816 B16320.40;44558 B16320.14;44753 B16320.16;38719 B16320.58;45057 B16320.60;41809 B16320.18;45612 B16320.20;41819 B16320.42;45617 B16320.84;43059 B16320.22;46360 B16320.24;45719 B16320.54;46022 B16320.56;46557 B16320.26;46839 B16320.28;46562 B16320.69;46844 B16320.70;47040 B16320.30;47155 B16320.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14275 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1485811) 67108864, degreeTerms% "14275 1;14280 -1;23389 -1;24089 -1;31859 -1;34362 -1;31864 -1;34367 -1;39872 -1;40322 -1;31948 -1;34574 -1;40120 -1;40812 -1;40129 -1;40816 -1;44653 -1;44753 -1;44001 -1;45057 -1;45376 -1;45612 -1;45391 -1;45617 -1;46310 -1;46360 -1;45866 -1;46022 -1;46743 -1;46839 -1;46749 -1;46844 -1;47093 -1;47155 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14280 B16320.0;23389 B16320.65;24089 B16320.62;31859 B16320.71;34362 B16320.4;31864 B16320.76;34367 B16320.36;39872 B16320.86;40322 B16320.8;31948 B16320.51;34574 B16320.52;40120 B16320.11;40812 B16320.12;40129 B16320.39;40816 B16320.40;44653 B16320.87;44753 B16320.16;44001 B16320.59;45057 B16320.60;45376 B16320.72;45612 B16320.20;45391 B16320.88;45617 B16320.84;46310 B16320.23;46360 B16320.24;45866 B16320.55;46022 B16320.56;46743 B16320.27;46839 B16320.28;46749 B16320.47;46844 B16320.70;47093 B16320.31;47155 B16320.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14275 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-209169) 16777216, degreeTerms% "14275 1;14279 -1;26927 -1;29638 -1;31859 -1;34362 -1;33902 -1;36132 -1;39872 -1;40322 -1;38770 -1;39771 -1;40120 -1;40812 -1;44273 -1;44558 -1;44653 -1;44753 -1;39640 -1;41809 -1;45376 -1;45612 -1;42417 -1;43059 -1;46310 -1;46360 -1;46476 -1;46557 -1;46743 -1;46839 -1;46952 -1;47040 -1;47093 -1;47155 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14279 B16320.0;26927 B16320.1;29638 B16320.2;31859 B16320.71;34362 B16320.4;33902 B16320.5;36132 B16320.6;39872 B16320.86;40322 B16320.8;38770 B16320.73;39771 B16320.10;40120 B16320.11;40812 B16320.12;44273 B16320.13;44558 B16320.14;44653 B16320.87;44753 B16320.16;39640 B16320.17;41809 B16320.18;45376 B16320.72;45612 B16320.20;42417 B16320.21;43059 B16320.22;46310 B16320.23;46360 B16320.24;46476 B16320.74;46557 B16320.26;46743 B16320.27;46839 B16320.28;46952 B16320.29;47040 B16320.30;47093 B16320.31;47155 B16320.32"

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

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14275 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-287641) 16777216, degreeTerms% "14275 1;14278 -1;26944 -1;29647 -1;31864 -1;34367 -1;33902 -1;36132 -1;39872 -1;40322 -1;38758 -1;39775 -1;40129 -1;40816 -1;44273 -1;44558 -1;44653 -1;44753 -1;39649 -1;41819 -1;45391 -1;45617 -1;42417 -1;43059 -1;46310 -1;46360 -1;46464 -1;46562 -1;46749 -1;46844 -1;46952 -1;47040 -1;47093 -1;47155 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14278 B16320.0;26944 B16320.33;29647 B16320.34;31864 B16320.76;34367 B16320.36;33902 B16320.5;36132 B16320.6;39872 B16320.86;40322 B16320.8;38758 B16320.79;39775 B16320.38;40129 B16320.39;40816 B16320.40;44273 B16320.13;44558 B16320.14;44653 B16320.87;44753 B16320.16;39649 B16320.41;41819 B16320.42;45391 B16320.88;45617 B16320.84;42417 B16320.21;43059 B16320.22;46310 B16320.23;46360 B16320.24;46464 B16320.80;46562 B16320.69;46749 B16320.47;46844 B16320.70;46952 B16320.29;47040 B16320.30;47093 B16320.31;47155 B16320.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14275 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-628925) 67108864, degreeTerms% "14275 1;14277 -1;30793 -1;31620 -1;31948 -1;34574 -1;38770 -1;39771 -1;40120 -1;40812 -1;38758 -1;39775 -1;40129 -1;40816 -1;44273 -1;44558 -1;44653 -1;44753 -1;44359 -1;45719 -1;45866 -1;46022 -1;46476 -1;46557 -1;46743 -1;46839 -1;46464 -1;46562 -1;46749 -1;46844 -1;46952 -1;47040 -1;47093 -1;47155 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14277 B16320.0;30793 B16320.81;31620 B16320.50;31948 B16320.51;34574 B16320.52;38770 B16320.73;39771 B16320.10;40120 B16320.11;40812 B16320.12;38758 B16320.79;39775 B16320.38;40129 B16320.39;40816 B16320.40;44273 B16320.13;44558 B16320.14;44653 B16320.87;44753 B16320.16;44359 B16320.82;45719 B16320.54;45866 B16320.55;46022 B16320.56;46476 B16320.74;46557 B16320.26;46743 B16320.27;46839 B16320.28;46464 B16320.80;46562 B16320.69;46749 B16320.47;46844 B16320.70;46952 B16320.29;47040 B16320.30;47093 B16320.31;47155 B16320.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14275 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1082849) 67108864, degreeTerms% "14275 1;14276 -1;37921 -1;38719 -1;44001 -1;45057 -1;39640 -1;41809 -1;45376 -1;45612 -1;39649 -1;41819 -1;45391 -1;45617 -1;42417 -1;43059 -1;46310 -1;46360 -1;44359 -1;45719 -1;45866 -1;46022 -1;46476 -1;46557 -1;46743 -1;46839 -1;46464 -1;46562 -1;46749 -1;46844 -1;46952 -1;47040 -1;47093 -1;47155 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14276 B16320.0;37921 B16320.57;38719 B16320.58;44001 B16320.59;45057 B16320.60;39640 B16320.17;41809 B16320.18;45376 B16320.72;45612 B16320.20;39649 B16320.41;41819 B16320.42;45391 B16320.88;45617 B16320.84;42417 B16320.21;43059 B16320.22;46310 B16320.23;46360 B16320.24;44359 B16320.82;45719 B16320.54;45866 B16320.55;46022 B16320.56;46476 B16320.74;46557 B16320.26;46743 B16320.27;46839 B16320.28;46464 B16320.80;46562 B16320.69;46749 B16320.47;46844 B16320.70;46952 B16320.29;47040 B16320.30;47093 B16320.31;47155 B16320.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16464
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16480

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14282 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-87689) 4194304, degreeTerms% "14282 1;14287 -1;23162 -1;24090 -1;29657 -2;34376 -2;36139 -1;40328 -1;31623 -1;34582 -1;39780 -2;40821 -2;44560 -1;44754 -1;38704 -1;45046 -1;41830 -2;45619 -2;43065 -1;46361 -1;45721 -1;46024 -1;46565 -2;46847 -2;47041 -1;47156 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14287 B16320.0;23162 B16320.61;24090 B16320.62;29657 B16320.2;34376 B16320.4;29657 B16320.34;34376 B16320.36;36139 B16320.6;40328 B16320.8;31623 B16320.50;34582 B16320.52;39780 B16320.10;40821 B16320.12;39780 B16320.38;40821 B16320.40;44560 B16320.14;44754 B16320.16;38704 B16320.58;45046 B16320.60;41830 B16320.18;45619 B16320.83;41830 B16320.42;45619 B16320.84;43065 B16320.22;46361 B16320.85;45721 B16320.54;46024 B16320.56;46565 B16320.26;46847 B16320.28;46565 B16320.69;46847 B16320.70;47041 B16320.30;47156 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14282 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1170985) 67108864, degreeTerms% "14282 1;14286 -1;23390 -1;24090 -1;31867 -2;34376 -2;39881 -1;40328 -1;31959 -1;34582 -1;40145 -2;40821 -2;44664 -1;44754 -1;43972 -1;45046 -1;45403 -2;45619 -2;46329 -1;46361 -1;45868 -1;46024 -1;46752 -2;46847 -2;47094 -1;47156 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14286 B16320.0;23390 B16320.65;24090 B16320.62;31867 B16320.71;34376 B16320.4;31867 B16320.76;34376 B16320.36;39881 B16320.86;40328 B16320.8;31959 B16320.51;34582 B16320.52;40145 B16320.11;40821 B16320.12;40145 B16320.39;40821 B16320.40;44664 B16320.87;44754 B16320.16;43972 B16320.59;45046 B16320.60;45403 B16320.72;45619 B16320.83;45403 B16320.88;45619 B16320.84;46329 B16320.23;46361 B16320.85;45868 B16320.55;46024 B16320.56;46752 B16320.27;46847 B16320.28;46752 B16320.47;46847 B16320.70;47094 B16320.31;47156 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14282 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-595041) 33554432, degreeTerms% "14282 1;14285 -1;26980 -1;29657 -1;31867 -1;34376 -1;33931 -1;36139 -1;39881 -1;40328 -1;38794 -1;39780 -1;40145 -1;40821 -1;44276 -1;44560 -1;44664 -1;44754 -1;39668 -1;41830 -1;45403 -1;45619 -1;42451 -1;43065 -1;46329 -1;46361 -1;46504 -1;46565 -1;46752 -1;46847 -1;46953 -1;47041 -1;47094 -1;47156 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14285 B16320.66;26980 B16320.1;29657 B16320.2;31867 B16320.71;34376 B16320.4;33931 B16320.5;36139 B16320.6;39881 B16320.86;40328 B16320.8;38794 B16320.9;39780 B16320.10;40145 B16320.11;40821 B16320.12;44276 B16320.13;44560 B16320.14;44664 B16320.87;44754 B16320.16;39668 B16320.17;41830 B16320.18;45403 B16320.72;45619 B16320.83;42451 B16320.21;43065 B16320.22;46329 B16320.23;46361 B16320.85;46504 B16320.25;46565 B16320.26;46752 B16320.27;46847 B16320.28;46953 B16320.29;47041 B16320.30;47094 B16320.31;47156 B16320.32"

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

noncomputable def row3 : WeightedRow := ⟨mkRat (-595041) 33554432, degreeTerms% "14282 1;14285 -1;26980 -1;29657 -1;31867 -1;34376 -1;33931 -1;36139 -1;39881 -1;40328 -1;38794 -1;39780 -1;40145 -1;40821 -1;44276 -1;44560 -1;44664 -1;44754 -1;39668 -1;41830 -1;45403 -1;45619 -1;42451 -1;43065 -1;46329 -1;46361 -1;46504 -1;46565 -1;46752 -1;46847 -1;46953 -1;47041 -1;47094 -1;47156 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14282 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1284847) 67108864, degreeTerms% "14282 1;14284 -1;30824 -1;31623 -1;31959 -1;34582 -1;38794 -2;39780 -2;40145 -2;40821 -2;44276 -1;44560 -1;44664 -1;44754 -1;44376 -1;45721 -1;45868 -1;46024 -1;46504 -2;46565 -2;46752 -2;46847 -2;46953 -1;47041 -1;47094 -1;47156 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14284 B16320.0;30824 B16320.49;31623 B16320.50;31959 B16320.51;34582 B16320.52;38794 B16320.9;39780 B16320.10;40145 B16320.11;40821 B16320.12;38794 B16320.37;39780 B16320.38;40145 B16320.39;40821 B16320.40;44276 B16320.13;44560 B16320.14;44664 B16320.87;44754 B16320.16;44376 B16320.53;45721 B16320.54;45868 B16320.55;46024 B16320.56;46504 B16320.25;46565 B16320.26;46752 B16320.27;46847 B16320.28;46504 B16320.45;46565 B16320.69;46752 B16320.47;46847 B16320.70;46953 B16320.29;47041 B16320.30;47094 B16320.31;47156 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14282 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1022069) 67108864, degreeTerms% "14282 1;14283 -1;37882 -1;38704 -1;43972 -1;45046 -1;39668 -2;41830 -2;45403 -2;45619 -2;42451 -1;43065 -1;46329 -1;46361 -1;44376 -1;45721 -1;45868 -1;46024 -1;46504 -2;46565 -2;46752 -2;46847 -2;46953 -1;47041 -1;47094 -1;47156 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14283 B16320.0;37882 B16320.57;38704 B16320.58;43972 B16320.59;45046 B16320.60;39668 B16320.17;41830 B16320.18;45403 B16320.72;45619 B16320.83;39668 B16320.41;41830 B16320.42;45403 B16320.88;45619 B16320.84;42451 B16320.21;43065 B16320.22;46329 B16320.23;46361 B16320.85;44376 B16320.53;45721 B16320.54;45868 B16320.55;46024 B16320.56;46504 B16320.25;46565 B16320.26;46752 B16320.27;46847 B16320.28;46504 B16320.45;46565 B16320.69;46752 B16320.47;46847 B16320.70;46953 B16320.29;47041 B16320.30;47094 B16320.31;47156 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14288 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-324469) 16777216, degreeTerms% "14288 1;14293 -1;23163 -1;24092 -1;29643 -2;34377 -2;36128 -1;40329 -1;31625 -1;34585 -1;39782 -2;40823 -2;44561 -1;44755 -1;38706 -1;45050 -1;41803 -2;45607 -2;43053 -1;46355 -1;45724 -1;46028 -1;46568 -2;46850 -2;47042 -1;47157 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14293 B16320.0;23163 B16320.61;24092 B16320.62;29643 B16320.2;34377 B16320.4;29643 B16320.34;34377 B16320.36;36128 B16320.6;40329 B16320.8;31625 B16320.50;34585 B16320.52;39782 B16320.10;40823 B16320.12;39782 B16320.38;40823 B16320.40;44561 B16320.14;44755 B16320.16;38706 B16320.58;45050 B16320.60;41803 B16320.18;45607 B16320.20;41803 B16320.42;45607 B16320.44;43053 B16320.22;46355 B16320.24;45724 B16320.54;46028 B16320.56;46568 B16320.26;46850 B16320.28;46568 B16320.69;46850 B16320.70;47042 B16320.30;47157 B16320.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14288 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-454685) 67108864, degreeTerms% "14288 1;14292 -1;23395 -1;24092 -1;31870 -2;34377 -2;39883 -1;40329 -1;31965 -1;34585 -1;40151 -2;40823 -2;44666 -1;44755 -1;43980 -1;45050 -1;45366 -2;45607 -2;46303 -1;46355 -1;45872 -1;46028 -1;46757 -2;46850 -2;47095 -1;47157 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14292 B16320.0;23395 B16320.65;24092 B16320.62;31870 B16320.71;34377 B16320.4;31870 B16320.76;34377 B16320.36;39883 B16320.86;40329 B16320.8;31965 B16320.51;34585 B16320.52;40151 B16320.11;40823 B16320.12;40151 B16320.39;40823 B16320.40;44666 B16320.87;44755 B16320.16;43980 B16320.59;45050 B16320.60;45366 B16320.72;45607 B16320.20;45366 B16320.88;45607 B16320.44;46303 B16320.23;46355 B16320.24;45872 B16320.55;46028 B16320.56;46757 B16320.27;46850 B16320.28;46757 B16320.47;46850 B16320.70;47095 B16320.31;47157 B16320.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14288 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-217371) 33554432, degreeTerms% "14288 1;14291 -1;26936 -1;29643 -1;31870 -1;34377 -1;33885 -1;36128 -1;39883 -1;40329 -1;38783 -1;39782 -1;40151 -1;40823 -1;44277 -1;44561 -1;44666 -1;44755 -1;39623 -1;41803 -1;45366 -1;45607 -1;42397 -1;43053 -1;46303 -1;46355 -1;46488 -1;46568 -1;46757 -1;46850 -1;46954 -1;47042 -1;47095 -1;47157 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14291 B16320.66;26936 B16320.1;29643 B16320.2;31870 B16320.71;34377 B16320.4;33885 B16320.5;36128 B16320.6;39883 B16320.86;40329 B16320.8;38783 B16320.73;39782 B16320.10;40151 B16320.11;40823 B16320.12;44277 B16320.13;44561 B16320.14;44666 B16320.87;44755 B16320.16;39623 B16320.17;41803 B16320.18;45366 B16320.72;45607 B16320.20;42397 B16320.21;43053 B16320.22;46303 B16320.23;46355 B16320.24;46488 B16320.74;46568 B16320.26;46757 B16320.27;46850 B16320.28;46954 B16320.29;47042 B16320.30;47095 B16320.31;47157 B16320.32"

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

noncomputable def row9 : WeightedRow := ⟨mkRat (-217371) 33554432, degreeTerms% "14288 1;14291 -1;26936 -1;29643 -1;31870 -1;34377 -1;33885 -1;36128 -1;39883 -1;40329 -1;38783 -1;39782 -1;40151 -1;40823 -1;44277 -1;44561 -1;44666 -1;44755 -1;39623 -1;41803 -1;45366 -1;45607 -1;42397 -1;43053 -1;46303 -1;46355 -1;46488 -1;46568 -1;46757 -1;46850 -1;46954 -1;47042 -1;47095 -1;47157 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14288 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-339819) 33554432, degreeTerms% "14288 1;14290 -1;30825 -1;31625 -1;31965 -1;34585 -1;38783 -2;39782 -2;40151 -2;40823 -2;44277 -1;44561 -1;44666 -1;44755 -1;44381 -1;45724 -1;45872 -1;46028 -1;46488 -2;46568 -2;46757 -2;46850 -2;46954 -1;47042 -1;47095 -1;47157 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14290 B16320.0;30825 B16320.49;31625 B16320.50;31965 B16320.51;34585 B16320.52;38783 B16320.73;39782 B16320.10;40151 B16320.11;40823 B16320.12;38783 B16320.79;39782 B16320.38;40151 B16320.39;40823 B16320.40;44277 B16320.13;44561 B16320.14;44666 B16320.87;44755 B16320.16;44381 B16320.53;45724 B16320.54;45872 B16320.55;46028 B16320.56;46488 B16320.74;46568 B16320.26;46757 B16320.27;46850 B16320.28;46488 B16320.80;46568 B16320.69;46757 B16320.47;46850 B16320.70;46954 B16320.29;47042 B16320.30;47095 B16320.31;47157 B16320.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14288 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-625579) 67108864, degreeTerms% "14288 1;14289 -1;37887 -1;38706 -1;43980 -1;45050 -1;39623 -2;41803 -2;45366 -2;45607 -2;42397 -1;43053 -1;46303 -1;46355 -1;44381 -1;45724 -1;45872 -1;46028 -1;46488 -2;46568 -2;46757 -2;46850 -2;46954 -1;47042 -1;47095 -1;47157 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14289 B16320.0;37887 B16320.57;38706 B16320.58;43980 B16320.59;45050 B16320.60;39623 B16320.17;41803 B16320.18;45366 B16320.72;45607 B16320.20;39623 B16320.41;41803 B16320.42;45366 B16320.88;45607 B16320.44;42397 B16320.21;43053 B16320.22;46303 B16320.23;46355 B16320.24;44381 B16320.53;45724 B16320.54;45872 B16320.55;46028 B16320.56;46488 B16320.74;46568 B16320.26;46757 B16320.27;46850 B16320.28;46488 B16320.80;46568 B16320.69;46757 B16320.47;46850 B16320.70;46954 B16320.29;47042 B16320.30;47095 B16320.31;47157 B16320.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14294 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-669825) 33554432, degreeTerms% "14294 1;14300 -1;23164 -1;24093 -1;29648 -1;34378 -1;29658 -1;34380 -1;36138 -1;40331 -1;31621 -1;34583 -1;39781 -1;40822 -1;39784 -1;40824 -1;44562 -1;44756 -1;38708 -1;45051 -1;41821 -1;45621 -1;41828 -1;45622 -1;43064 -1;46363 -1;45716 -1;46027 -1;46567 -1;46849 -1;46569 -1;46851 -1;47043 -1;47158 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14300 B16320.0;23164 B16320.61;24093 B16320.62;29648 B16320.2;34378 B16320.4;29658 B16320.34;34380 B16320.36;36138 B16320.6;40331 B16320.8;31621 B16320.67;34583 B16320.52;39781 B16320.10;40822 B16320.12;39784 B16320.38;40824 B16320.40;44562 B16320.14;44756 B16320.16;38708 B16320.58;45051 B16320.60;41821 B16320.18;45621 B16320.83;41828 B16320.42;45622 B16320.84;43064 B16320.22;46363 B16320.24;45716 B16320.68;46027 B16320.56;46567 B16320.26;46849 B16320.28;46569 B16320.69;46851 B16320.70;47043 B16320.30;47158 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14294 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-27479) 2097152, degreeTerms% "14294 1;14299 -1;23396 -1;24093 -1;31871 -1;34378 -1;31876 -1;34380 -1;39884 -1;40331 -1;31963 -1;34583 -1;40150 -1;40822 -1;40153 -1;40824 -1;44667 -1;44756 -1;43981 -1;45051 -1;45393 -1;45621 -1;45401 -1;45622 -1;46324 -1;46363 -1;45871 -1;46027 -1;46756 -1;46849 -1;46758 -1;46851 -1;47096 -1;47158 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14299 B16320.0;23396 B16320.65;24093 B16320.62;31871 B16320.71;34378 B16320.4;31876 B16320.76;34380 B16320.36;39884 B16320.86;40331 B16320.8;31963 B16320.51;34583 B16320.52;40150 B16320.11;40822 B16320.12;40153 B16320.39;40824 B16320.40;44667 B16320.87;44756 B16320.16;43981 B16320.59;45051 B16320.60;45393 B16320.72;45621 B16320.83;45401 B16320.88;45622 B16320.84;46324 B16320.23;46363 B16320.24;45871 B16320.55;46027 B16320.56;46756 B16320.27;46849 B16320.28;46758 B16320.47;46851 B16320.70;47096 B16320.31;47158 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14294 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-377439) 33554432, degreeTerms% "14294 1;14298 -1;26945 -1;29648 -1;31871 -1;34378 -1;33915 -1;36138 -1;39884 -1;40331 -1;38759 -1;39781 -1;40150 -1;40822 -1;44278 -1;44562 -1;44667 -1;44756 -1;39644 -1;41821 -1;45393 -1;45621 -1;42437 -1;43064 -1;46324 -1;46363 -1;46460 -1;46567 -1;46756 -1;46849 -1;46955 -1;47043 -1;47096 -1;47158 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14298 B16320.0;26945 B16320.1;29648 B16320.2;31871 B16320.71;34378 B16320.4;33915 B16320.5;36138 B16320.6;39884 B16320.86;40331 B16320.8;38759 B16320.73;39781 B16320.10;40150 B16320.11;40822 B16320.12;44278 B16320.13;44562 B16320.14;44667 B16320.87;44756 B16320.16;39644 B16320.17;41821 B16320.18;45393 B16320.72;45621 B16320.83;42437 B16320.21;43064 B16320.22;46324 B16320.23;46363 B16320.24;46460 B16320.74;46567 B16320.26;46756 B16320.27;46849 B16320.28;46955 B16320.29;47043 B16320.30;47096 B16320.31;47158 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14294 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1669117) 67108864, degreeTerms% "14294 1;14297 -1;26981 -1;29658 -1;31876 -1;34380 -1;33915 -1;36138 -1;39884 -1;40331 -1;38793 -1;39784 -1;40153 -1;40824 -1;44278 -1;44562 -1;44667 -1;44756 -1;39674 -1;41828 -1;45401 -1;45622 -1;42437 -1;43064 -1;46324 -1;46363 -1;46501 -1;46569 -1;46758 -1;46851 -1;46955 -1;47043 -1;47096 -1;47158 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14297 B16320.0;26981 B16320.33;29658 B16320.34;31876 B16320.76;34380 B16320.36;33915 B16320.5;36138 B16320.6;39884 B16320.86;40331 B16320.8;38793 B16320.79;39784 B16320.38;40153 B16320.39;40824 B16320.40;44278 B16320.13;44562 B16320.14;44667 B16320.87;44756 B16320.16;39674 B16320.41;41828 B16320.42;45401 B16320.88;45622 B16320.84;42437 B16320.21;43064 B16320.22;46324 B16320.23;46363 B16320.24;46501 B16320.80;46569 B16320.69;46758 B16320.47;46851 B16320.70;46955 B16320.29;47043 B16320.30;47096 B16320.31;47158 B16320.32"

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

end EN.Certificate.ReplayDegreeRows.Rows16480
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16496

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14294 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1016899) 67108864, degreeTerms% "14294 1;14296 -1;30794 -1;31621 -1;31963 -1;34583 -1;38759 -1;39781 -1;40150 -1;40822 -1;38793 -1;39784 -1;40153 -1;40824 -1;44278 -1;44562 -1;44667 -1;44756 -1;44353 -1;45716 -1;45871 -1;46027 -1;46460 -1;46567 -1;46756 -1;46849 -1;46501 -1;46569 -1;46758 -1;46851 -1;46955 -1;47043 -1;47096 -1;47158 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14296 B16320.0;30794 B16320.49;31621 B16320.67;31963 B16320.51;34583 B16320.52;38759 B16320.73;39781 B16320.10;40150 B16320.11;40822 B16320.12;38793 B16320.79;39784 B16320.38;40153 B16320.39;40824 B16320.40;44278 B16320.13;44562 B16320.14;44667 B16320.87;44756 B16320.16;44353 B16320.53;45716 B16320.68;45871 B16320.55;46027 B16320.56;46460 B16320.74;46567 B16320.26;46756 B16320.27;46849 B16320.28;46501 B16320.80;46569 B16320.69;46758 B16320.47;46851 B16320.70;46955 B16320.29;47043 B16320.30;47096 B16320.31;47158 B16320.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14294 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-591717) 67108864, degreeTerms% "14294 1;14295 -1;37889 -1;38708 -1;43981 -1;45051 -1;39644 -1;41821 -1;45393 -1;45621 -1;39674 -1;41828 -1;45401 -1;45622 -1;42437 -1;43064 -1;46324 -1;46363 -1;44353 -1;45716 -1;45871 -1;46027 -1;46460 -1;46567 -1;46756 -1;46849 -1;46501 -1;46569 -1;46758 -1;46851 -1;46955 -1;47043 -1;47096 -1;47158 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14295 B16320.0;37889 B16320.57;38708 B16320.58;43981 B16320.59;45051 B16320.60;39644 B16320.17;41821 B16320.18;45393 B16320.72;45621 B16320.83;39674 B16320.41;41828 B16320.42;45401 B16320.88;45622 B16320.84;42437 B16320.21;43064 B16320.22;46324 B16320.23;46363 B16320.24;44353 B16320.53;45716 B16320.68;45871 B16320.55;46027 B16320.56;46460 B16320.74;46567 B16320.26;46756 B16320.27;46849 B16320.28;46501 B16320.80;46569 B16320.69;46758 B16320.47;46851 B16320.70;46955 B16320.29;47043 B16320.30;47096 B16320.31;47158 B16320.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14301 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-364367) 33554432, degreeTerms% "14301 1;14306 -1;23165 -1;24094 -1;29639 -2;34381 -2;36125 -1;40332 -1;31626 -1;34592 -1;39791 -2;40828 -2;44564 -1;44757 -1;38713 -1;45061 -1;41797 -2;45600 -2;43050 -1;46351 -1;45727 -1;46039 -1;46570 -2;46852 -2;47044 -1;47159 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14306 B16320.0;23165 B16320.61;24094 B16320.62;29639 B16320.2;34381 B16320.4;29639 B16320.34;34381 B16320.36;36125 B16320.6;40332 B16320.8;31626 B16320.50;34592 B16320.52;39791 B16320.10;40828 B16320.12;39791 B16320.38;40828 B16320.40;44564 B16320.14;44757 B16320.16;38713 B16320.58;45061 B16320.60;41797 B16320.18;45600 B16320.20;41797 B16320.42;45600 B16320.44;43050 B16320.22;46351 B16320.24;45727 B16320.54;46039 B16320.56;46570 B16320.63;46852 B16320.64;46570 B16320.46;46852 B16320.48;47044 B16320.30;47159 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14301 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-522915) 67108864, degreeTerms% "14301 1;14305 -1;23417 -1;24094 -1;31882 -2;34381 -2;39886 -1;40332 -1;31989 -1;34592 -1;40190 -2;40828 -2;44670 -1;44757 -1;44029 -1;45061 -1;45356 -2;45600 -2;46298 -1;46351 -1;45883 -1;46039 -1;46777 -2;46852 -2;47097 -1;47159 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14305 B16320.0;23417 B16320.65;24094 B16320.62;31882 B16320.71;34381 B16320.4;31882 B16320.76;34381 B16320.36;39886 B16320.7;40332 B16320.8;31989 B16320.51;34592 B16320.52;40190 B16320.11;40828 B16320.12;40190 B16320.39;40828 B16320.40;44670 B16320.15;44757 B16320.16;44029 B16320.59;45061 B16320.60;45356 B16320.72;45600 B16320.20;45356 B16320.88;45600 B16320.44;46298 B16320.23;46351 B16320.24;45883 B16320.55;46039 B16320.56;46777 B16320.27;46852 B16320.64;46777 B16320.47;46852 B16320.48;47097 B16320.31;47159 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14301 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-416003) 33554432, degreeTerms% "14301 1;14304 -1;26928 -1;29639 -1;31882 -1;34381 -1;33877 -1;36125 -1;39886 -1;40332 -1;38776 -1;39791 -1;40190 -1;40828 -1;44281 -1;44564 -1;44670 -1;44757 -1;39618 -1;41797 -1;45356 -1;45600 -1;42389 -1;43050 -1;46298 -1;46351 -1;46483 -1;46570 -1;46777 -1;46852 -1;46956 -1;47044 -1;47097 -1;47159 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14304 B16320.66;26928 B16320.1;29639 B16320.2;31882 B16320.71;34381 B16320.4;33877 B16320.5;36125 B16320.6;39886 B16320.7;40332 B16320.8;38776 B16320.73;39791 B16320.10;40190 B16320.11;40828 B16320.12;44281 B16320.13;44564 B16320.14;44670 B16320.15;44757 B16320.16;39618 B16320.17;41797 B16320.18;45356 B16320.72;45600 B16320.20;42389 B16320.21;43050 B16320.22;46298 B16320.23;46351 B16320.24;46483 B16320.74;46570 B16320.63;46777 B16320.27;46852 B16320.64;46956 B16320.29;47044 B16320.30;47097 B16320.31;47159 B16320.32"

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

noncomputable def row5 : WeightedRow := ⟨mkRat (-416003) 33554432, degreeTerms% "14301 1;14304 -1;26928 -1;29639 -1;31882 -1;34381 -1;33877 -1;36125 -1;39886 -1;40332 -1;38776 -1;39791 -1;40190 -1;40828 -1;44281 -1;44564 -1;44670 -1;44757 -1;39618 -1;41797 -1;45356 -1;45600 -1;42389 -1;43050 -1;46298 -1;46351 -1;46483 -1;46570 -1;46777 -1;46852 -1;46956 -1;47044 -1;47097 -1;47159 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14301 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-68549) 4194304, degreeTerms% "14301 1;14303 -1;30826 -1;31626 -1;31989 -1;34592 -1;38776 -2;39791 -2;40190 -2;40828 -2;44281 -1;44564 -1;44670 -1;44757 -1;44399 -1;45727 -1;45883 -1;46039 -1;46483 -2;46570 -2;46777 -2;46852 -2;46956 -1;47044 -1;47097 -1;47159 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14303 B16320.0;30826 B16320.49;31626 B16320.50;31989 B16320.51;34592 B16320.52;38776 B16320.73;39791 B16320.10;40190 B16320.11;40828 B16320.12;38776 B16320.79;39791 B16320.38;40190 B16320.39;40828 B16320.40;44281 B16320.13;44564 B16320.14;44670 B16320.15;44757 B16320.16;44399 B16320.53;45727 B16320.54;45883 B16320.55;46039 B16320.56;46483 B16320.74;46570 B16320.63;46777 B16320.27;46852 B16320.64;46483 B16320.80;46570 B16320.46;46777 B16320.47;46852 B16320.48;46956 B16320.29;47044 B16320.30;47097 B16320.31;47159 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14301 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-359387) 33554432, degreeTerms% "14301 1;14302 -1;37915 -1;38713 -1;44029 -1;45061 -1;39618 -2;41797 -2;45356 -2;45600 -2;42389 -1;43050 -1;46298 -1;46351 -1;44399 -1;45727 -1;45883 -1;46039 -1;46483 -2;46570 -2;46777 -2;46852 -2;46956 -1;47044 -1;47097 -1;47159 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14302 B16320.0;37915 B16320.57;38713 B16320.58;44029 B16320.59;45061 B16320.60;39618 B16320.17;41797 B16320.18;45356 B16320.72;45600 B16320.20;39618 B16320.41;41797 B16320.42;45356 B16320.88;45600 B16320.44;42389 B16320.21;43050 B16320.22;46298 B16320.23;46351 B16320.24;44399 B16320.53;45727 B16320.54;45883 B16320.55;46039 B16320.56;46483 B16320.74;46570 B16320.63;46777 B16320.27;46852 B16320.64;46483 B16320.80;46570 B16320.46;46777 B16320.47;46852 B16320.48;46956 B16320.29;47044 B16320.30;47097 B16320.31;47159 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14307 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2140523) 67108864, degreeTerms% "14307 1;14313 -1;23166 -1;24095 -1;29640 -1;34382 -1;29644 -1;34384 -1;36127 -1;40334 -1;31622 -1;34589 -1;39787 -1;40826 -1;39793 -1;40830 -1;44565 -1;44759 -1;38715 -1;45062 -1;41800 -1;45603 -1;41802 -1;45605 -1;43052 -1;46353 -1;45720 -1;46038 -1;46571 -1;46853 -1;46572 -1;46854 -1;47045 -1;47160 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14313 B16320.0;23166 B16320.61;24095 B16320.62;29640 B16320.2;34382 B16320.4;29644 B16320.34;34384 B16320.36;36127 B16320.6;40334 B16320.8;31622 B16320.67;34589 B16320.52;39787 B16320.10;40826 B16320.12;39793 B16320.38;40830 B16320.40;44565 B16320.14;44759 B16320.16;38715 B16320.58;45062 B16320.60;41800 B16320.18;45603 B16320.20;41802 B16320.42;45605 B16320.44;43052 B16320.22;46353 B16320.24;45720 B16320.68;46038 B16320.56;46571 B16320.26;46853 B16320.28;46572 B16320.46;46854 B16320.48;47045 B16320.30;47160 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14307 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1830421) 67108864, degreeTerms% "14307 1;14312 -1;23418 -1;24095 -1;31883 -1;34382 -1;31888 -1;34384 -1;39887 -1;40334 -1;31986 -1;34589 -1;40186 -1;40826 -1;40192 -1;40830 -1;44671 -1;44759 -1;44030 -1;45062 -1;45359 -1;45603 -1;45365 -1;45605 -1;46301 -1;46353 -1;45882 -1;46038 -1;46775 -1;46853 -1;46778 -1;46854 -1;47098 -1;47160 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14312 B16320.0;23418 B16320.65;24095 B16320.62;31883 B16320.71;34382 B16320.4;31888 B16320.76;34384 B16320.36;39887 B16320.86;40334 B16320.8;31986 B16320.51;34589 B16320.52;40186 B16320.11;40826 B16320.12;40192 B16320.39;40830 B16320.40;44671 B16320.87;44759 B16320.16;44030 B16320.59;45062 B16320.60;45359 B16320.72;45603 B16320.20;45365 B16320.88;45605 B16320.44;46301 B16320.23;46353 B16320.24;45882 B16320.55;46038 B16320.56;46775 B16320.27;46853 B16320.28;46778 B16320.47;46854 B16320.48;47098 B16320.31;47160 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14307 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1078967) 33554432, degreeTerms% "14307 1;14311 -1;26929 -1;29640 -1;31883 -1;34382 -1;33880 -1;36127 -1;39887 -1;40334 -1;38750 -1;39787 -1;40186 -1;40826 -1;44282 -1;44565 -1;44671 -1;44759 -1;39620 -1;41800 -1;45359 -1;45603 -1;42393 -1;43052 -1;46301 -1;46353 -1;46454 -1;46571 -1;46775 -1;46853 -1;46957 -1;47045 -1;47098 -1;47160 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14311 B16320.0;26929 B16320.1;29640 B16320.2;31883 B16320.71;34382 B16320.4;33880 B16320.5;36127 B16320.6;39887 B16320.86;40334 B16320.8;38750 B16320.73;39787 B16320.10;40186 B16320.11;40826 B16320.12;44282 B16320.13;44565 B16320.14;44671 B16320.87;44759 B16320.16;39620 B16320.17;41800 B16320.18;45359 B16320.72;45603 B16320.20;42393 B16320.21;43052 B16320.22;46301 B16320.23;46353 B16320.24;46454 B16320.74;46571 B16320.26;46775 B16320.27;46853 B16320.28;46957 B16320.29;47045 B16320.30;47098 B16320.31;47160 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14307 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2292977) 67108864, degreeTerms% "14307 1;14310 -1;26937 -1;29644 -1;31888 -1;34384 -1;33880 -1;36127 -1;39887 -1;40334 -1;38778 -1;39793 -1;40192 -1;40830 -1;44282 -1;44565 -1;44671 -1;44759 -1;39629 -1;41802 -1;45365 -1;45605 -1;42393 -1;43052 -1;46301 -1;46353 -1;46485 -1;46572 -1;46778 -1;46854 -1;46957 -1;47045 -1;47098 -1;47160 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14310 B16320.0;26937 B16320.33;29644 B16320.34;31888 B16320.76;34384 B16320.36;33880 B16320.5;36127 B16320.6;39887 B16320.86;40334 B16320.8;38778 B16320.79;39793 B16320.38;40192 B16320.39;40830 B16320.40;44282 B16320.13;44565 B16320.14;44671 B16320.87;44759 B16320.16;39629 B16320.41;41802 B16320.42;45365 B16320.88;45605 B16320.44;42393 B16320.21;43052 B16320.22;46301 B16320.23;46353 B16320.24;46485 B16320.80;46572 B16320.46;46778 B16320.47;46854 B16320.48;46957 B16320.29;47045 B16320.30;47098 B16320.31;47160 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14307 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-230989) 8388608, degreeTerms% "14307 1;14309 -1;30795 -1;31622 -1;31986 -1;34589 -1;38750 -1;39787 -1;40186 -1;40826 -1;38778 -1;39793 -1;40192 -1;40830 -1;44282 -1;44565 -1;44671 -1;44759 -1;44360 -1;45720 -1;45882 -1;46038 -1;46454 -1;46571 -1;46775 -1;46853 -1;46485 -1;46572 -1;46778 -1;46854 -1;46957 -1;47045 -1;47098 -1;47160 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14309 B16320.0;30795 B16320.49;31622 B16320.67;31986 B16320.51;34589 B16320.52;38750 B16320.73;39787 B16320.10;40186 B16320.11;40826 B16320.12;38778 B16320.79;39793 B16320.38;40192 B16320.39;40830 B16320.40;44282 B16320.13;44565 B16320.14;44671 B16320.87;44759 B16320.16;44360 B16320.53;45720 B16320.68;45882 B16320.55;46038 B16320.56;46454 B16320.74;46571 B16320.26;46775 B16320.27;46853 B16320.28;46485 B16320.80;46572 B16320.46;46778 B16320.47;46854 B16320.48;46957 B16320.29;47045 B16320.30;47098 B16320.31;47160 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14307 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-998139) 33554432, degreeTerms% "14307 1;14308 -1;37917 -1;38715 -1;44030 -1;45062 -1;39620 -1;41800 -1;45359 -1;45603 -1;39629 -1;41802 -1;45365 -1;45605 -1;42393 -1;43052 -1;46301 -1;46353 -1;44360 -1;45720 -1;45882 -1;46038 -1;46454 -1;46571 -1;46775 -1;46853 -1;46485 -1;46572 -1;46778 -1;46854 -1;46957 -1;47045 -1;47098 -1;47160 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14308 B16320.0;37917 B16320.57;38715 B16320.58;44030 B16320.59;45062 B16320.60;39620 B16320.17;41800 B16320.18;45359 B16320.72;45603 B16320.20;39629 B16320.41;41802 B16320.42;45365 B16320.88;45605 B16320.44;42393 B16320.21;43052 B16320.22;46301 B16320.23;46353 B16320.24;44360 B16320.53;45720 B16320.68;45882 B16320.55;46038 B16320.56;46454 B16320.74;46571 B16320.26;46775 B16320.27;46853 B16320.28;46485 B16320.80;46572 B16320.46;46778 B16320.47;46854 B16320.48;46957 B16320.29;47045 B16320.30;47098 B16320.31;47160 B16320.32"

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
  DegreeReuse.fromVerified 4 ⟨6015, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14314 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-725503) 33554432, degreeTerms% "14314 1;14320 -1;23167 -1;24096 -1;29645 -1;34385 -1;29659 -1;34390 -1;36134 -1;40339 -1;31616 -1;34586 -1;39786 -1;40825 -1;39798 -1;40832 -1;44567 -1;44761 -1;38720 -1;45063 -1;41818 -1;45619 -1;41827 -1;45623 -1;43062 -1;46361 -1;45713 -1;46036 -1;46570 -1;46852 -1;46573 -1;46855 -1;47046 -1;47161 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14320 B16320.0;23167 B16320.61;24096 B16320.62;29645 B16320.2;34385 B16320.4;29659 B16320.34;34390 B16320.36;36134 B16320.6;40339 B16320.8;31616 B16320.67;34586 B16320.52;39786 B16320.10;40825 B16320.12;39798 B16320.38;40832 B16320.40;44567 B16320.14;44761 B16320.16;38720 B16320.58;45063 B16320.60;41818 B16320.18;45619 B16320.20;41827 B16320.42;45623 B16320.44;43062 B16320.22;46361 B16320.24;45713 B16320.68;46036 B16320.56;46570 B16320.26;46852 B16320.28;46573 B16320.69;46855 B16320.70;47046 B16320.30;47161 B16320.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14314 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1174167) 67108864, degreeTerms% "14314 1;14319 -1;23419 -1;24096 -1;31889 -1;34385 -1;31897 -1;34390 -1;39888 -1;40339 -1;31983 -1;34586 -1;40185 -1;40825 -1;40197 -1;40832 -1;44673 -1;44761 -1;44031 -1;45063 -1;45389 -1;45619 -1;45400 -1;45623 -1;46321 -1;46361 -1;45880 -1;46036 -1;46774 -1;46852 -1;46779 -1;46855 -1;47099 -1;47161 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14319 B16320.0;23419 B16320.65;24096 B16320.62;31889 B16320.71;34385 B16320.4;31897 B16320.35;34390 B16320.36;39888 B16320.86;40339 B16320.8;31983 B16320.51;34586 B16320.52;40185 B16320.11;40825 B16320.12;40197 B16320.39;40832 B16320.40;44673 B16320.87;44761 B16320.16;44031 B16320.59;45063 B16320.60;45389 B16320.72;45619 B16320.20;45400 B16320.43;45623 B16320.44;46321 B16320.23;46361 B16320.24;45880 B16320.55;46036 B16320.56;46774 B16320.27;46852 B16320.28;46779 B16320.47;46855 B16320.70;47099 B16320.31;47161 B16320.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16496
end
end
