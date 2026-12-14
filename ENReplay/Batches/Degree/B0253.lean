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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows16128
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P025
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P044
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P059
public import ENReplay.Keys.P061
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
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
namespace EN.Certificate.ReplayDegreeRows.Rows16192

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13965 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1241831) 67108864, degreeTerms% "13965 1;13971 -1;23105 -1;24039 -1;29463 -1;34250 -1;29485 -1;34258 -1;35987 -1;40238 -1;31585 -1;34497 -1;39660 -1;40731 -1;39668 -1;40737 -1;44498 -1;44701 -1;38440 -1;44998 -1;41289 -1;45525 -1;41345 -1;45546 -1;42423 -1;46314 -1;45682 -1;45932 -1;46492 -1;46759 -1;46504 -1;46765 -1;46879 -1;47035 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13971 B16128.33;23105 B16128.58;24039 B16128.59;29463 B16128.2;34250 B16128.4;29485 B16128.60;34258 B16128.61;35987 B16128.6;40238 B16128.8;31585 B16128.35;34497 B16128.37;39660 B16128.10;40731 B16128.12;39668 B16128.39;40737 B16128.41;44498 B16128.14;44701 B16128.16;38440 B16128.51;44998 B16128.53;41289 B16128.18;45525 B16128.20;41345 B16128.55;45546 B16128.57;42423 B16128.22;46314 B16128.24;45682 B16128.43;45932 B16128.45;46492 B16128.69;46759 B16128.28;46504 B16128.70;46765 B16128.49;46879 B16128.71;47035 B16128.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13965 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-959103) 67108864, degreeTerms% "13965 1;13970 -1;23328 -1;24039 -1;31769 -1;34250 -1;31781 -1;34258 -1;39824 -1;40238 -1;31898 -1;34497 -1;40004 -1;40731 -1;40017 -1;40737 -1;44598 -1;44701 -1;43930 -1;44998 -1;45196 -1;45525 -1;45247 -1;45546 -1;45746 -1;46314 -1;45805 -1;45932 -1;46635 -1;46759 -1;46644 -1;46765 -1;46947 -1;47035 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13970 B16128.33;23328 B16128.62;24039 B16128.59;31769 B16128.3;34250 B16128.4;31781 B16128.63;34258 B16128.61;39824 B16128.65;40238 B16128.8;31898 B16128.36;34497 B16128.37;40004 B16128.11;40731 B16128.12;40017 B16128.40;40737 B16128.41;44598 B16128.66;44701 B16128.16;43930 B16128.52;44998 B16128.53;45196 B16128.19;45525 B16128.20;45247 B16128.56;45546 B16128.57;45746 B16128.23;46314 B16128.24;45805 B16128.44;45932 B16128.45;46635 B16128.27;46759 B16128.28;46644 B16128.48;46765 B16128.49;46947 B16128.31;47035 B16128.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13965 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-827915) 67108864, degreeTerms% "13965 1;13969 -1;26237 -1;29463 -1;31769 -1;34250 -1;29961 -1;35987 -1;39824 -1;40238 -1;37150 -1;39660 -1;40004 -1;40731 -1;41522 -1;44498 -1;44598 -1;44701 -1;33695 -1;41289 -1;45196 -1;45525 -1;36439 -1;42423 -1;45746 -1;46314 -1;42243 -1;46492 -1;46635 -1;46759 -1;43114 -1;46879 -1;46947 -1;47035 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13969 B16128.33;26237 B16128.1;29463 B16128.2;31769 B16128.3;34250 B16128.4;29961 B16128.5;35987 B16128.6;39824 B16128.65;40238 B16128.8;37150 B16128.9;39660 B16128.10;40004 B16128.11;40731 B16128.12;41522 B16128.13;44498 B16128.14;44598 B16128.66;44701 B16128.16;33695 B16128.17;41289 B16128.18;45196 B16128.19;45525 B16128.20;36439 B16128.21;42423 B16128.22;45746 B16128.23;46314 B16128.24;42243 B16128.25;46492 B16128.69;46635 B16128.27;46759 B16128.28;43114 B16128.29;46879 B16128.71;46947 B16128.31;47035 B16128.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13965 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-426075) 33554432, degreeTerms% "13965 1;13968 -1;26276 -1;29485 -1;31781 -1;34258 -1;29961 -1;35987 -1;39824 -1;40238 -1;37202 -1;39668 -1;40017 -1;40737 -1;41522 -1;44498 -1;44598 -1;44701 -1;33737 -1;41345 -1;45247 -1;45546 -1;36439 -1;42423 -1;45746 -1;46314 -1;42272 -1;46504 -1;46644 -1;46765 -1;43114 -1;46879 -1;46947 -1;47035 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13968 B16128.33;26276 B16128.67;29485 B16128.60;31781 B16128.63;34258 B16128.61;29961 B16128.5;35987 B16128.6;39824 B16128.65;40238 B16128.8;37202 B16128.38;39668 B16128.39;40017 B16128.40;40737 B16128.41;41522 B16128.13;44498 B16128.14;44598 B16128.66;44701 B16128.16;33737 B16128.54;41345 B16128.55;45247 B16128.56;45546 B16128.57;36439 B16128.21;42423 B16128.22;45746 B16128.23;46314 B16128.24;42272 B16128.73;46504 B16128.70;46644 B16128.48;46765 B16128.49;43114 B16128.29;46879 B16128.71;46947 B16128.31;47035 B16128.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13965 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-311327) 33554432, degreeTerms% "13965 1;13967 -1;30359 -1;31585 -1;31898 -1;34497 -1;37150 -1;39660 -1;40004 -1;40731 -1;37202 -1;39668 -1;40017 -1;40737 -1;41522 -1;44498 -1;44598 -1;44701 -1;39941 -1;45682 -1;45805 -1;45932 -1;42243 -1;46492 -1;46635 -1;46759 -1;42272 -1;46504 -1;46644 -1;46765 -1;43114 -1;46879 -1;46947 -1;47035 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13967 B16128.33;30359 B16128.34;31585 B16128.35;31898 B16128.36;34497 B16128.37;37150 B16128.9;39660 B16128.10;40004 B16128.11;40731 B16128.12;37202 B16128.38;39668 B16128.39;40017 B16128.40;40737 B16128.41;41522 B16128.13;44498 B16128.14;44598 B16128.66;44701 B16128.16;39941 B16128.42;45682 B16128.43;45805 B16128.44;45932 B16128.45;42243 B16128.25;46492 B16128.69;46635 B16128.27;46759 B16128.28;42272 B16128.73;46504 B16128.70;46644 B16128.48;46765 B16128.49;43114 B16128.29;46879 B16128.71;46947 B16128.31;47035 B16128.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13965 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-812351) 67108864, degreeTerms% "13965 1;13966 -1;31013 -1;38440 -1;43930 -1;44998 -1;33695 -1;41289 -1;45196 -1;45525 -1;33737 -1;41345 -1;45247 -1;45546 -1;36439 -1;42423 -1;45746 -1;46314 -1;39941 -1;45682 -1;45805 -1;45932 -1;42243 -1;46492 -1;46635 -1;46759 -1;42272 -1;46504 -1;46644 -1;46765 -1;43114 -1;46879 -1;46947 -1;47035 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13966 B16128.33;31013 B16128.50;38440 B16128.51;43930 B16128.52;44998 B16128.53;33695 B16128.17;41289 B16128.18;45196 B16128.19;45525 B16128.20;33737 B16128.54;41345 B16128.55;45247 B16128.56;45546 B16128.57;36439 B16128.21;42423 B16128.22;45746 B16128.23;46314 B16128.24;39941 B16128.42;45682 B16128.43;45805 B16128.44;45932 B16128.45;42243 B16128.25;46492 B16128.69;46635 B16128.27;46759 B16128.28;42272 B16128.73;46504 B16128.70;46644 B16128.48;46765 B16128.49;43114 B16128.29;46879 B16128.71;46947 B16128.31;47035 B16128.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13972 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2760977) 67108864, degreeTerms% "13972 1;13977 -1;23106 -1;24040 -1;29467 -2;34251 -2;35989 -1;40239 -1;31586 -1;34498 -1;39661 -2;40732 -2;44499 -1;44702 -1;38442 -1;44999 -1;41296 -2;45528 -2;42425 -1;46316 -1;45683 -1;45933 -1;46494 -2;46760 -2;46880 -1;47036 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13977 B16128.33;23106 B16128.58;24040 B16128.59;29467 B16128.2;34251 B16128.4;29467 B16128.60;34251 B16128.61;35989 B16128.6;40239 B16128.8;31586 B16128.35;34498 B16128.37;39661 B16128.10;40732 B16128.12;39661 B16128.39;40732 B16128.41;44499 B16128.14;44702 B16128.16;38442 B16128.51;44999 B16128.53;41296 B16128.18;45528 B16128.20;41296 B16128.55;45528 B16128.57;42425 B16128.22;46316 B16128.24;45683 B16128.43;45933 B16128.45;46494 B16128.69;46760 B16128.28;46494 B16128.70;46760 B16128.49;46880 B16128.71;47036 B16128.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13972 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-910119) 33554432, degreeTerms% "13972 1;13976 -1;23329 -1;24040 -1;31770 -2;34251 -2;39825 -1;40239 -1;31899 -1;34498 -1;40005 -2;40732 -2;44599 -1;44702 -1;43931 -1;44999 -1;45202 -2;45528 -2;45749 -1;46316 -1;45806 -1;45933 -1;46636 -2;46760 -2;46948 -1;47036 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13976 B16128.33;23329 B16128.62;24040 B16128.59;31770 B16128.3;34251 B16128.4;31770 B16128.63;34251 B16128.61;39825 B16128.65;40239 B16128.8;31899 B16128.36;34498 B16128.37;40005 B16128.11;40732 B16128.12;40005 B16128.40;40732 B16128.41;44599 B16128.66;44702 B16128.16;43931 B16128.52;44999 B16128.53;45202 B16128.19;45528 B16128.20;45202 B16128.56;45528 B16128.57;45749 B16128.23;46316 B16128.24;45806 B16128.44;45933 B16128.45;46636 B16128.27;46760 B16128.28;46636 B16128.48;46760 B16128.49;46948 B16128.31;47036 B16128.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13972 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2173747) 67108864, degreeTerms% "13972 1;13975 -1;26243 -1;29467 -1;31770 -1;34251 -1;29964 -1;35989 -1;39825 -1;40239 -1;37158 -1;39661 -1;40005 -1;40732 -1;41524 -1;44499 -1;44599 -1;44702 -1;33702 -1;41296 -1;45202 -1;45528 -1;36441 -1;42425 -1;45749 -1;46316 -1;42252 -1;46494 -1;46636 -1;46760 -1;43115 -1;46880 -1;46948 -1;47036 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13975 B16128.0;26243 B16128.1;29467 B16128.2;31770 B16128.3;34251 B16128.4;29964 B16128.5;35989 B16128.6;39825 B16128.65;40239 B16128.8;37158 B16128.9;39661 B16128.10;40005 B16128.11;40732 B16128.12;41524 B16128.13;44499 B16128.14;44599 B16128.66;44702 B16128.16;33702 B16128.17;41296 B16128.18;45202 B16128.19;45528 B16128.20;36441 B16128.21;42425 B16128.22;45749 B16128.23;46316 B16128.24;42252 B16128.25;46494 B16128.69;46636 B16128.27;46760 B16128.28;43115 B16128.29;46880 B16128.71;46948 B16128.31;47036 B16128.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-2173747) 67108864, degreeTerms% "13972 1;13975 -1;26243 -1;29467 -1;31770 -1;34251 -1;29964 -1;35989 -1;39825 -1;40239 -1;37158 -1;39661 -1;40005 -1;40732 -1;41524 -1;44499 -1;44599 -1;44702 -1;33702 -1;41296 -1;45202 -1;45528 -1;36441 -1;42425 -1;45749 -1;46316 -1;42252 -1;46494 -1;46636 -1;46760 -1;43115 -1;46880 -1;46948 -1;47036 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13972 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1122081) 33554432, degreeTerms% "13972 1;13974 -1;30360 -1;31586 -1;31899 -1;34498 -1;37158 -2;39661 -2;40005 -2;40732 -2;41524 -1;44499 -1;44599 -1;44702 -1;39942 -1;45683 -1;45806 -1;45933 -1;42252 -2;46494 -2;46636 -2;46760 -2;43115 -1;46880 -1;46948 -1;47036 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13974 B16128.33;30360 B16128.34;31586 B16128.35;31899 B16128.36;34498 B16128.37;37158 B16128.9;39661 B16128.10;40005 B16128.11;40732 B16128.12;37158 B16128.38;39661 B16128.39;40005 B16128.40;40732 B16128.41;41524 B16128.13;44499 B16128.14;44599 B16128.66;44702 B16128.16;39942 B16128.42;45683 B16128.43;45806 B16128.44;45933 B16128.45;42252 B16128.25;46494 B16128.69;46636 B16128.27;46760 B16128.28;42252 B16128.46;46494 B16128.70;46636 B16128.48;46760 B16128.49;43115 B16128.29;46880 B16128.71;46948 B16128.31;47036 B16128.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13972 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-293747) 8388608, degreeTerms% "13972 1;13973 -1;31014 -1;38442 -1;43931 -1;44999 -1;33702 -2;41296 -2;45202 -2;45528 -2;36441 -1;42425 -1;45749 -1;46316 -1;39942 -1;45683 -1;45806 -1;45933 -1;42252 -2;46494 -2;46636 -2;46760 -2;43115 -1;46880 -1;46948 -1;47036 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13973 B16128.33;31014 B16128.50;38442 B16128.51;43931 B16128.52;44999 B16128.53;33702 B16128.17;41296 B16128.18;45202 B16128.19;45528 B16128.20;33702 B16128.54;41296 B16128.55;45202 B16128.56;45528 B16128.57;36441 B16128.21;42425 B16128.22;45749 B16128.23;46316 B16128.24;39942 B16128.42;45683 B16128.43;45806 B16128.44;45933 B16128.45;42252 B16128.25;46494 B16128.69;46636 B16128.27;46760 B16128.28;42252 B16128.46;46494 B16128.70;46636 B16128.48;46760 B16128.49;43115 B16128.29;46880 B16128.71;46948 B16128.31;47036 B16128.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13978 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-861295) 67108864, degreeTerms% "13978 1;13984 -1;23107 -1;24041 -1;29468 -1;34253 -1;29486 -1;34260 -1;35991 -1;40241 -1;31587 -1;34500 -1;39662 -1;40733 -1;39669 -1;40739 -1;44500 -1;44703 -1;38431 -1;44993 -1;41298 -1;45531 -1;41347 -1;45549 -1;42431 -1;46320 -1;45677 -1;45934 -1;46497 -1;46761 -1;46506 -1;46766 -1;46882 -1;47037 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13984 B16128.33;23107 B16128.58;24041 B16128.59;29468 B16128.2;34253 B16128.4;29486 B16128.60;34260 B16128.61;35991 B16128.6;40241 B16128.8;31587 B16128.35;34500 B16128.37;39662 B16128.10;40733 B16128.12;39669 B16128.39;40739 B16128.41;44500 B16128.14;44703 B16128.16;38431 B16128.51;44993 B16128.53;41298 B16128.18;45531 B16128.20;41347 B16128.55;45549 B16128.57;42431 B16128.22;46320 B16128.24;45677 B16128.43;45934 B16128.45;46497 B16128.69;46761 B16128.28;46506 B16128.70;46766 B16128.49;46882 B16128.71;47037 B16128.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13978 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-986893) 67108864, degreeTerms% "13978 1;13983 -1;23330 -1;24041 -1;31771 -1;34253 -1;31782 -1;34260 -1;39827 -1;40241 -1;31900 -1;34500 -1;40007 -1;40733 -1;40019 -1;40739 -1;44601 -1;44703 -1;43922 -1;44993 -1;45204 -1;45531 -1;45249 -1;45549 -1;45754 -1;46320 -1;45801 -1;45934 -1;46637 -1;46761 -1;46645 -1;46766 -1;46949 -1;47037 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13983 B16128.33;23330 B16128.62;24041 B16128.59;31771 B16128.3;34253 B16128.4;31782 B16128.63;34260 B16128.61;39827 B16128.65;40241 B16128.8;31900 B16128.68;34500 B16128.37;40007 B16128.11;40733 B16128.12;40019 B16128.40;40739 B16128.41;44601 B16128.66;44703 B16128.16;43922 B16128.52;44993 B16128.53;45204 B16128.19;45531 B16128.20;45249 B16128.56;45549 B16128.57;45754 B16128.23;46320 B16128.24;45801 B16128.44;45934 B16128.45;46637 B16128.27;46761 B16128.28;46645 B16128.48;46766 B16128.49;46949 B16128.31;47037 B16128.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13978 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-103477) 67108864, degreeTerms% "13978 1;13982 -1;26245 -1;29468 -1;31771 -1;34253 -1;29969 -1;35991 -1;39827 -1;40241 -1;37159 -1;39662 -1;40007 -1;40733 -1;41529 -1;44500 -1;44601 -1;44703 -1;33698 -1;41298 -1;45204 -1;45531 -1;36444 -1;42431 -1;45754 -1;46320 -1;42246 -1;46497 -1;46637 -1;46761 -1;43117 -1;46882 -1;46949 -1;47037 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13982 B16128.33;26245 B16128.1;29468 B16128.2;31771 B16128.3;34253 B16128.4;29969 B16128.5;35991 B16128.6;39827 B16128.65;40241 B16128.8;37159 B16128.9;39662 B16128.10;40007 B16128.11;40733 B16128.12;41529 B16128.13;44500 B16128.14;44601 B16128.66;44703 B16128.16;33698 B16128.17;41298 B16128.18;45204 B16128.19;45531 B16128.20;36444 B16128.21;42431 B16128.22;45754 B16128.23;46320 B16128.24;42246 B16128.25;46497 B16128.69;46637 B16128.27;46761 B16128.28;43117 B16128.29;46882 B16128.71;46949 B16128.31;47037 B16128.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13978 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-187975) 16777216, degreeTerms% "13978 1;13981 -1;26278 -1;29486 -1;31782 -1;34260 -1;29969 -1;35991 -1;39827 -1;40241 -1;37203 -1;39669 -1;40019 -1;40739 -1;41529 -1;44500 -1;44601 -1;44703 -1;33723 -1;41347 -1;45249 -1;45549 -1;36444 -1;42431 -1;45754 -1;46320 -1;42264 -1;46506 -1;46645 -1;46766 -1;43117 -1;46882 -1;46949 -1;47037 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13981 B16128.33;26278 B16128.67;29486 B16128.60;31782 B16128.63;34260 B16128.61;29969 B16128.5;35991 B16128.6;39827 B16128.65;40241 B16128.8;37203 B16128.38;39669 B16128.39;40019 B16128.40;40739 B16128.41;41529 B16128.13;44500 B16128.14;44601 B16128.66;44703 B16128.16;33723 B16128.54;41347 B16128.55;45249 B16128.56;45549 B16128.57;36444 B16128.21;42431 B16128.22;45754 B16128.23;46320 B16128.24;42264 B16128.46;46506 B16128.70;46645 B16128.48;46766 B16128.49;43117 B16128.29;46882 B16128.71;46949 B16128.31;47037 B16128.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16192
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16208

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13978 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-614997) 33554432, degreeTerms% "13978 1;13980 -1;30361 -1;31587 -1;31900 -1;34500 -1;37159 -1;39662 -1;40007 -1;40733 -1;37203 -1;39669 -1;40019 -1;40739 -1;41529 -1;44500 -1;44601 -1;44703 -1;39908 -1;45677 -1;45801 -1;45934 -1;42246 -1;46497 -1;46637 -1;46761 -1;42264 -1;46506 -1;46645 -1;46766 -1;43117 -1;46882 -1;46949 -1;47037 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13980 B16128.33;30361 B16128.34;31587 B16128.35;31900 B16128.68;34500 B16128.37;37159 B16128.9;39662 B16128.10;40007 B16128.11;40733 B16128.12;37203 B16128.38;39669 B16128.39;40019 B16128.40;40739 B16128.41;41529 B16128.13;44500 B16128.14;44601 B16128.66;44703 B16128.16;39908 B16128.42;45677 B16128.43;45801 B16128.44;45934 B16128.45;42246 B16128.25;46497 B16128.69;46637 B16128.27;46761 B16128.28;42264 B16128.46;46506 B16128.70;46645 B16128.48;46766 B16128.49;43117 B16128.29;46882 B16128.71;46949 B16128.31;47037 B16128.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13978 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-80155) 16777216, degreeTerms% "13978 1;13979 -1;30988 -1;38431 -1;43922 -1;44993 -1;33698 -1;41298 -1;45204 -1;45531 -1;33723 -1;41347 -1;45249 -1;45549 -1;36444 -1;42431 -1;45754 -1;46320 -1;39908 -1;45677 -1;45801 -1;45934 -1;42246 -1;46497 -1;46637 -1;46761 -1;42264 -1;46506 -1;46645 -1;46766 -1;43117 -1;46882 -1;46949 -1;47037 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13979 B16128.33;30988 B16128.50;38431 B16128.51;43922 B16128.52;44993 B16128.53;33698 B16128.17;41298 B16128.18;45204 B16128.19;45531 B16128.20;33723 B16128.54;41347 B16128.55;45249 B16128.56;45549 B16128.57;36444 B16128.21;42431 B16128.22;45754 B16128.23;46320 B16128.24;39908 B16128.42;45677 B16128.43;45801 B16128.44;45934 B16128.45;42246 B16128.25;46497 B16128.69;46637 B16128.27;46761 B16128.28;42264 B16128.46;46506 B16128.70;46645 B16128.48;46766 B16128.49;43117 B16128.29;46882 B16128.71;46949 B16128.31;47037 B16128.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13985 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-17621) 1048576, degreeTerms% "13985 1;13991 -1;23108 -1;24042 -1;29464 -1;34254 -1;29473 -1;34261 -1;35984 -1;40242 -1;31588 -1;34504 -1;39664 -1;40735 -1;39671 -1;40741 -1;44501 -1;44704 -1;38438 -1;45001 -1;41278 -1;45517 -1;41285 -1;45520 -1;42392 -1;46300 -1;45684 -1;45939 -1;46455 -1;46762 -1;46458 -1;46767 -1;46859 -1;47038 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13991 B16128.33;23108 B16128.58;24042 B16128.59;29464 B16128.2;34254 B16128.4;29473 B16128.60;34261 B16128.61;35984 B16128.6;40242 B16128.8;31588 B16128.35;34504 B16128.37;39664 B16128.10;40735 B16128.12;39671 B16128.39;40741 B16128.41;44501 B16128.14;44704 B16128.16;38438 B16128.51;45001 B16128.53;41278 B16128.18;45517 B16128.20;41285 B16128.55;45520 B16128.57;42392 B16128.22;46300 B16128.24;45684 B16128.43;45939 B16128.45;46455 B16128.69;46762 B16128.28;46458 B16128.70;46767 B16128.49;46859 B16128.71;47038 B16128.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13985 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-305279) 16777216, degreeTerms% "13985 1;13990 -1;23336 -1;24042 -1;31774 -1;34254 -1;31785 -1;34261 -1;39832 -1;40242 -1;31905 -1;34504 -1;40013 -1;40735 -1;40025 -1;40741 -1;44606 -1;44704 -1;43938 -1;45001 -1;45185 -1;45517 -1;45191 -1;45520 -1;45730 -1;46300 -1;45808 -1;45939 -1;46642 -1;46762 -1;46649 -1;46767 -1;46950 -1;47038 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13990 B16128.33;23336 B16128.62;24042 B16128.59;31774 B16128.3;34254 B16128.4;31785 B16128.63;34261 B16128.61;39832 B16128.65;40242 B16128.8;31905 B16128.36;34504 B16128.37;40013 B16128.11;40735 B16128.12;40025 B16128.40;40741 B16128.41;44606 B16128.66;44704 B16128.16;43938 B16128.52;45001 B16128.53;45185 B16128.19;45517 B16128.20;45191 B16128.56;45520 B16128.57;45730 B16128.23;46300 B16128.24;45808 B16128.44;45939 B16128.45;46642 B16128.27;46762 B16128.28;46649 B16128.48;46767 B16128.49;46950 B16128.31;47038 B16128.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13985 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1256313) 67108864, degreeTerms% "13985 1;13989 -1;26228 -1;29464 -1;31774 -1;34254 -1;29944 -1;35984 -1;39832 -1;40242 -1;37151 -1;39664 -1;40013 -1;40735 -1;41494 -1;44501 -1;44606 -1;44704 -1;33665 -1;41278 -1;45185 -1;45517 -1;36419 -1;42392 -1;45730 -1;46300 -1;42227 -1;46455 -1;46642 -1;46762 -1;43090 -1;46859 -1;46950 -1;47038 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13989 B16128.33;26228 B16128.1;29464 B16128.2;31774 B16128.3;34254 B16128.4;29944 B16128.5;35984 B16128.6;39832 B16128.65;40242 B16128.8;37151 B16128.9;39664 B16128.10;40013 B16128.11;40735 B16128.12;41494 B16128.13;44501 B16128.14;44606 B16128.66;44704 B16128.16;33665 B16128.17;41278 B16128.18;45185 B16128.19;45517 B16128.20;36419 B16128.21;42392 B16128.22;45730 B16128.23;46300 B16128.24;42227 B16128.72;46455 B16128.69;46642 B16128.27;46762 B16128.28;43090 B16128.29;46859 B16128.71;46950 B16128.31;47038 B16128.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13985 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1115845) 67108864, degreeTerms% "13985 1;13988 -1;26234 -1;29473 -1;31785 -1;34261 -1;29944 -1;35984 -1;39832 -1;40242 -1;37167 -1;39671 -1;40025 -1;40741 -1;41494 -1;44501 -1;44606 -1;44704 -1;33672 -1;41285 -1;45191 -1;45520 -1;36419 -1;42392 -1;45730 -1;46300 -1;42233 -1;46458 -1;46649 -1;46767 -1;43090 -1;46859 -1;46950 -1;47038 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13988 B16128.33;26234 B16128.67;29473 B16128.60;31785 B16128.63;34261 B16128.61;29944 B16128.5;35984 B16128.6;39832 B16128.65;40242 B16128.8;37167 B16128.38;39671 B16128.39;40025 B16128.40;40741 B16128.41;41494 B16128.13;44501 B16128.14;44606 B16128.66;44704 B16128.16;33672 B16128.54;41285 B16128.55;45191 B16128.56;45520 B16128.57;36419 B16128.21;42392 B16128.22;45730 B16128.23;46300 B16128.24;42233 B16128.73;46458 B16128.70;46649 B16128.48;46767 B16128.49;43090 B16128.29;46859 B16128.71;46950 B16128.31;47038 B16128.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13985 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-318519) 16777216, degreeTerms% "13985 1;13987 -1;30362 -1;31588 -1;31905 -1;34504 -1;37151 -1;39664 -1;40013 -1;40735 -1;37167 -1;39671 -1;40025 -1;40741 -1;41494 -1;44501 -1;44606 -1;44704 -1;39936 -1;45684 -1;45808 -1;45939 -1;42227 -1;46455 -1;46642 -1;46762 -1;42233 -1;46458 -1;46649 -1;46767 -1;43090 -1;46859 -1;46950 -1;47038 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13987 B16128.33;30362 B16128.34;31588 B16128.35;31905 B16128.36;34504 B16128.37;37151 B16128.9;39664 B16128.10;40013 B16128.11;40735 B16128.12;37167 B16128.38;39671 B16128.39;40025 B16128.40;40741 B16128.41;41494 B16128.13;44501 B16128.14;44606 B16128.66;44704 B16128.16;39936 B16128.42;45684 B16128.43;45808 B16128.44;45939 B16128.45;42227 B16128.72;46455 B16128.69;46642 B16128.27;46762 B16128.28;42233 B16128.73;46458 B16128.70;46649 B16128.48;46767 B16128.49;43090 B16128.29;46859 B16128.71;46950 B16128.31;47038 B16128.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13985 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-996839) 67108864, degreeTerms% "13985 1;13986 -1;30999 -1;38438 -1;43938 -1;45001 -1;33665 -1;41278 -1;45185 -1;45517 -1;33672 -1;41285 -1;45191 -1;45520 -1;36419 -1;42392 -1;45730 -1;46300 -1;39936 -1;45684 -1;45808 -1;45939 -1;42227 -1;46455 -1;46642 -1;46762 -1;42233 -1;46458 -1;46649 -1;46767 -1;43090 -1;46859 -1;46950 -1;47038 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13986 B16128.33;30999 B16128.50;38438 B16128.51;43938 B16128.52;45001 B16128.53;33665 B16128.17;41278 B16128.18;45185 B16128.19;45517 B16128.20;33672 B16128.54;41285 B16128.55;45191 B16128.56;45520 B16128.57;36419 B16128.21;42392 B16128.22;45730 B16128.23;46300 B16128.24;39936 B16128.42;45684 B16128.43;45808 B16128.44;45939 B16128.45;42227 B16128.72;46455 B16128.69;46642 B16128.27;46762 B16128.28;42233 B16128.73;46458 B16128.70;46649 B16128.48;46767 B16128.49;43090 B16128.29;46859 B16128.71;46950 B16128.31;47038 B16128.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13992 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (485) 16777216, degreeTerms% "13992 1;13998 -1;23109 -1;24043 -1;29465 -1;34255 -1;29487 -1;34264 -1;35988 -1;40244 -1;31577 -1;34501 -1;39663 -1;40734 -1;39673 -1;40743 -1;44502 -1;44705 -1;38441 -1;45002 -1;41291 -1;45527 -1;41346 -1;45547 -1;42424 -1;46315 -1;45667 -1;45937 -1;46484 -1;46763 -1;46500 -1;46769 -1;46873 -1;47039 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13998 B16128.33;23109 B16128.58;24043 B16128.59;29465 B16128.2;34255 B16128.4;29487 B16128.60;34264 B16128.61;35988 B16128.6;40244 B16128.8;31577 B16128.35;34501 B16128.37;39663 B16128.10;40734 B16128.12;39673 B16128.39;40743 B16128.41;44502 B16128.14;44705 B16128.16;38441 B16128.51;45002 B16128.53;41291 B16128.18;45527 B16128.20;41346 B16128.55;45547 B16128.57;42424 B16128.22;46315 B16128.24;45667 B16128.43;45937 B16128.45;46484 B16128.69;46763 B16128.28;46500 B16128.70;46769 B16128.49;46873 B16128.71;47039 B16128.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13992 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-517473) 67108864, degreeTerms% "13992 1;13997 -1;23337 -1;24043 -1;31775 -1;34255 -1;31791 -1;34264 -1;39833 -1;40244 -1;31902 -1;34501 -1;40012 -1;40734 -1;40027 -1;40743 -1;44607 -1;44705 -1;43939 -1;45002 -1;45198 -1;45527 -1;45248 -1;45547 -1;45748 -1;46315 -1;45785 -1;45937 -1;46641 -1;46763 -1;46650 -1;46769 -1;46951 -1;47039 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13997 B16128.33;23337 B16128.62;24043 B16128.59;31775 B16128.3;34255 B16128.4;31791 B16128.63;34264 B16128.61;39833 B16128.65;40244 B16128.8;31902 B16128.68;34501 B16128.37;40012 B16128.11;40734 B16128.12;40027 B16128.40;40743 B16128.41;44607 B16128.66;44705 B16128.16;43939 B16128.52;45002 B16128.53;45198 B16128.19;45527 B16128.20;45248 B16128.56;45547 B16128.57;45748 B16128.23;46315 B16128.24;45785 B16128.44;45937 B16128.45;46641 B16128.27;46763 B16128.28;46650 B16128.48;46769 B16128.49;46951 B16128.31;47039 B16128.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13992 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-98463) 33554432, degreeTerms% "13992 1;13996 -1;26238 -1;29465 -1;31775 -1;34255 -1;29962 -1;35988 -1;39833 -1;40244 -1;37129 -1;39663 -1;40012 -1;40734 -1;41502 -1;44502 -1;44607 -1;44705 -1;33686 -1;41291 -1;45198 -1;45527 -1;36433 -1;42424 -1;45748 -1;46315 -1;42226 -1;46484 -1;46641 -1;46763 -1;43096 -1;46873 -1;46951 -1;47039 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13996 B16128.33;26238 B16128.1;29465 B16128.2;31775 B16128.3;34255 B16128.4;29962 B16128.5;35988 B16128.6;39833 B16128.65;40244 B16128.8;37129 B16128.9;39663 B16128.10;40012 B16128.11;40734 B16128.12;41502 B16128.13;44502 B16128.14;44607 B16128.66;44705 B16128.16;33686 B16128.17;41291 B16128.18;45198 B16128.19;45527 B16128.20;36433 B16128.21;42424 B16128.22;45748 B16128.23;46315 B16128.24;42226 B16128.25;46484 B16128.69;46641 B16128.27;46763 B16128.28;43096 B16128.29;46873 B16128.71;46951 B16128.31;47039 B16128.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13992 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-98855) 33554432, degreeTerms% "13992 1;13995 -1;26277 -1;29487 -1;31791 -1;34264 -1;29962 -1;35988 -1;39833 -1;40244 -1;37188 -1;39673 -1;40027 -1;40743 -1;41502 -1;44502 -1;44607 -1;44705 -1;33735 -1;41346 -1;45248 -1;45547 -1;36433 -1;42424 -1;45748 -1;46315 -1;42267 -1;46500 -1;46650 -1;46769 -1;43096 -1;46873 -1;46951 -1;47039 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13995 B16128.33;26277 B16128.67;29487 B16128.60;31791 B16128.63;34264 B16128.61;29962 B16128.5;35988 B16128.6;39833 B16128.65;40244 B16128.8;37188 B16128.38;39673 B16128.39;40027 B16128.40;40743 B16128.41;41502 B16128.13;44502 B16128.14;44607 B16128.66;44705 B16128.16;33735 B16128.54;41346 B16128.55;45248 B16128.56;45547 B16128.57;36433 B16128.21;42424 B16128.22;45748 B16128.23;46315 B16128.24;42267 B16128.73;46500 B16128.70;46650 B16128.48;46769 B16128.49;43096 B16128.29;46873 B16128.71;46951 B16128.31;47039 B16128.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13992 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (170121) 67108864, degreeTerms% "13992 1;13994 -1;30338 -1;31577 -1;31902 -1;34501 -1;37129 -1;39663 -1;40012 -1;40734 -1;37188 -1;39673 -1;40027 -1;40743 -1;41502 -1;44502 -1;44607 -1;44705 -1;39922 -1;45667 -1;45785 -1;45937 -1;42226 -1;46484 -1;46641 -1;46763 -1;42267 -1;46500 -1;46650 -1;46769 -1;43096 -1;46873 -1;46951 -1;47039 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13994 B16128.33;30338 B16128.34;31577 B16128.35;31902 B16128.68;34501 B16128.37;37129 B16128.9;39663 B16128.10;40012 B16128.11;40734 B16128.12;37188 B16128.38;39673 B16128.39;40027 B16128.40;40743 B16128.41;41502 B16128.13;44502 B16128.14;44607 B16128.66;44705 B16128.16;39922 B16128.42;45667 B16128.43;45785 B16128.44;45937 B16128.45;42226 B16128.25;46484 B16128.69;46641 B16128.27;46763 B16128.28;42267 B16128.73;46500 B16128.70;46650 B16128.48;46769 B16128.49;43096 B16128.29;46873 B16128.71;46951 B16128.31;47039 B16128.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13992 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (235135) 33554432, degreeTerms% "13992 1;13993 -1;31009 -1;38441 -1;43939 -1;45002 -1;33686 -1;41291 -1;45198 -1;45527 -1;33735 -1;41346 -1;45248 -1;45547 -1;36433 -1;42424 -1;45748 -1;46315 -1;39922 -1;45667 -1;45785 -1;45937 -1;42226 -1;46484 -1;46641 -1;46763 -1;42267 -1;46500 -1;46650 -1;46769 -1;43096 -1;46873 -1;46951 -1;47039 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13993 B16128.33;31009 B16128.50;38441 B16128.51;43939 B16128.52;45002 B16128.53;33686 B16128.17;41291 B16128.18;45198 B16128.19;45527 B16128.20;33735 B16128.54;41346 B16128.55;45248 B16128.56;45547 B16128.57;36433 B16128.21;42424 B16128.22;45748 B16128.23;46315 B16128.24;39922 B16128.42;45667 B16128.43;45785 B16128.44;45937 B16128.45;42226 B16128.25;46484 B16128.69;46641 B16128.27;46763 B16128.28;42267 B16128.73;46500 B16128.70;46650 B16128.48;46769 B16128.49;43096 B16128.29;46873 B16128.71;46951 B16128.31;47039 B16128.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13999 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1174143) 33554432, degreeTerms% "13999 1;14005 -1;23110 -1;24044 -1;29469 -1;34257 -1;29478 -1;34262 -1;35990 -1;40246 -1;31578 -1;34502 -1;39666 -1;40736 -1;39670 -1;40740 -1;44503 -1;44707 -1;38443 -1;45003 -1;41297 -1;45529 -1;41315 -1;45541 -1;42426 -1;46317 -1;45668 -1;45938 -1;46493 -1;46764 -1;46486 -1;46768 -1;46875 -1;47040 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14005 B16128.33;23110 B16128.58;24044 B16128.59;29469 B16128.2;34257 B16128.4;29478 B16128.60;34262 B16128.61;35990 B16128.6;40246 B16128.8;31578 B16128.76;34502 B16128.37;39666 B16128.10;40736 B16128.12;39670 B16128.39;40740 B16128.41;44503 B16128.14;44707 B16128.16;38443 B16128.51;45003 B16128.53;41297 B16128.18;45529 B16128.20;41315 B16128.55;45541 B16128.57;42426 B16128.22;46317 B16128.24;45668 B16128.77;45938 B16128.45;46493 B16128.69;46764 B16128.28;46486 B16128.70;46768 B16128.49;46875 B16128.78;47040 B16128.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13999 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-786847) 33554432, degreeTerms% "13999 1;14004 -1;23338 -1;24044 -1;31780 -1;34257 -1;31786 -1;34262 -1;39835 -1;40246 -1;31903 -1;34502 -1;40015 -1;40736 -1;40024 -1;40740 -1;44609 -1;44707 -1;43940 -1;45003 -1;45203 -1;45529 -1;45221 -1;45541 -1;45751 -1;46317 -1;45786 -1;45938 -1;46643 -1;46764 -1;46648 -1;46768 -1;46952 -1;47040 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14004 B16128.33;23338 B16128.62;24044 B16128.59;31780 B16128.3;34257 B16128.4;31786 B16128.63;34262 B16128.61;39835 B16128.65;40246 B16128.8;31903 B16128.68;34502 B16128.37;40015 B16128.11;40736 B16128.12;40024 B16128.40;40740 B16128.41;44609 B16128.66;44707 B16128.16;43940 B16128.52;45003 B16128.53;45203 B16128.19;45529 B16128.20;45221 B16128.56;45541 B16128.57;45751 B16128.23;46317 B16128.24;45786 B16128.79;45938 B16128.45;46643 B16128.27;46764 B16128.28;46648 B16128.48;46768 B16128.49;46952 B16128.31;47040 B16128.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16208
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16224

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13999 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (95451) 8388608, degreeTerms% "13999 1;14003 -1;26244 -1;29469 -1;31780 -1;34257 -1;29965 -1;35990 -1;39835 -1;40246 -1;37154 -1;39666 -1;40015 -1;40736 -1;41506 -1;44503 -1;44609 -1;44707 -1;33701 -1;41297 -1;45203 -1;45529 -1;36435 -1;42426 -1;45751 -1;46317 -1;42248 -1;46493 -1;46643 -1;46764 -1;43099 -1;46875 -1;46952 -1;47040 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14003 B16128.33;26244 B16128.1;29469 B16128.2;31780 B16128.3;34257 B16128.4;29965 B16128.5;35990 B16128.6;39835 B16128.65;40246 B16128.8;37154 B16128.9;39666 B16128.10;40015 B16128.11;40736 B16128.12;41506 B16128.80;44503 B16128.14;44609 B16128.66;44707 B16128.16;33701 B16128.17;41297 B16128.18;45203 B16128.19;45529 B16128.20;36435 B16128.81;42426 B16128.22;45751 B16128.23;46317 B16128.24;42248 B16128.25;46493 B16128.69;46643 B16128.27;46764 B16128.28;43099 B16128.82;46875 B16128.78;46952 B16128.31;47040 B16128.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13999 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (6953) 2097152, degreeTerms% "13999 1;14002 -1;26251 -1;29478 -1;31786 -1;34262 -1;29965 -1;35990 -1;39835 -1;40246 -1;37137 -1;39670 -1;40024 -1;40740 -1;41506 -1;44503 -1;44609 -1;44707 -1;33693 -1;41315 -1;45221 -1;45541 -1;36435 -1;42426 -1;45751 -1;46317 -1;42235 -1;46486 -1;46648 -1;46768 -1;43099 -1;46875 -1;46952 -1;47040 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14002 B16128.33;26251 B16128.67;29478 B16128.60;31786 B16128.63;34262 B16128.61;29965 B16128.5;35990 B16128.6;39835 B16128.65;40246 B16128.8;37137 B16128.38;39670 B16128.39;40024 B16128.40;40740 B16128.41;41506 B16128.80;44503 B16128.14;44609 B16128.66;44707 B16128.16;33693 B16128.54;41315 B16128.55;45221 B16128.56;45541 B16128.57;36435 B16128.81;42426 B16128.22;45751 B16128.23;46317 B16128.24;42235 B16128.46;46486 B16128.70;46648 B16128.48;46768 B16128.49;43099 B16128.82;46875 B16128.78;46952 B16128.31;47040 B16128.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13999 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (111841) 16777216, degreeTerms% "13999 1;14001 -1;30339 -1;31578 -1;31903 -1;34502 -1;37154 -1;39666 -1;40015 -1;40736 -1;37137 -1;39670 -1;40024 -1;40740 -1;41506 -1;44503 -1;44609 -1;44707 -1;39924 -1;45668 -1;45786 -1;45938 -1;42248 -1;46493 -1;46643 -1;46764 -1;42235 -1;46486 -1;46648 -1;46768 -1;43099 -1;46875 -1;46952 -1;47040 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14001 B16128.33;30339 B16128.83;31578 B16128.76;31903 B16128.68;34502 B16128.37;37154 B16128.9;39666 B16128.10;40015 B16128.11;40736 B16128.12;37137 B16128.38;39670 B16128.39;40024 B16128.40;40740 B16128.41;41506 B16128.80;44503 B16128.14;44609 B16128.66;44707 B16128.16;39924 B16128.84;45668 B16128.77;45786 B16128.79;45938 B16128.45;42248 B16128.25;46493 B16128.69;46643 B16128.27;46764 B16128.28;42235 B16128.46;46486 B16128.70;46648 B16128.48;46768 B16128.49;43099 B16128.82;46875 B16128.78;46952 B16128.31;47040 B16128.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13999 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-111009) 67108864, degreeTerms% "13999 1;14000 -1;31011 -1;38443 -1;43940 -1;45003 -1;33701 -1;41297 -1;45203 -1;45529 -1;33693 -1;41315 -1;45221 -1;45541 -1;36435 -1;42426 -1;45751 -1;46317 -1;39924 -1;45668 -1;45786 -1;45938 -1;42248 -1;46493 -1;46643 -1;46764 -1;42235 -1;46486 -1;46648 -1;46768 -1;43099 -1;46875 -1;46952 -1;47040 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14000 B16128.33;31011 B16128.85;38443 B16128.51;43940 B16128.52;45003 B16128.53;33701 B16128.17;41297 B16128.18;45203 B16128.19;45529 B16128.20;33693 B16128.54;41315 B16128.55;45221 B16128.56;45541 B16128.57;36435 B16128.81;42426 B16128.22;45751 B16128.23;46317 B16128.24;39924 B16128.84;45668 B16128.77;45786 B16128.79;45938 B16128.45;42248 B16128.25;46493 B16128.69;46643 B16128.27;46764 B16128.28;42235 B16128.46;46486 B16128.70;46648 B16128.48;46768 B16128.49;43099 B16128.82;46875 B16128.78;46952 B16128.31;47040 B16128.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14006 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-380589) 33554432, degreeTerms% "14006 1;14011 -1;23111 -1;24045 -1;29488 -2;34271 -2;35997 -1;40252 -1;31589 -1;34510 -1;39675 -2;40745 -2;44505 -1;44708 -1;38428 -1;44992 -1;41352 -2;45558 -2;42453 -1;46331 -1;45675 -1;45940 -1;46507 -2;46770 -2;46883 -1;47041 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14011 B16128.33;23111 B16128.58;24045 B16128.59;29488 B16128.2;34271 B16128.4;29488 B16128.60;34271 B16128.61;35997 B16128.6;40252 B16128.8;31589 B16128.35;34510 B16128.37;39675 B16128.10;40745 B16128.12;39675 B16128.39;40745 B16128.41;44505 B16128.14;44708 B16128.16;38428 B16128.51;44992 B16128.53;41352 B16128.18;45558 B16128.20;41352 B16128.55;45558 B16128.57;42453 B16128.22;46331 B16128.24;45675 B16128.43;45940 B16128.45;46507 B16128.69;46770 B16128.28;46507 B16128.70;46770 B16128.49;46883 B16128.71;47041 B16128.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14006 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-804323) 67108864, degreeTerms% "14006 1;14010 -1;23339 -1;24045 -1;31792 -2;34271 -2;39844 -1;40252 -1;31906 -1;34510 -1;40040 -2;40745 -2;44620 -1;44708 -1;43921 -1;44992 -1;45256 -2;45558 -2;45770 -1;46331 -1;45800 -1;45940 -1;46651 -2;46770 -2;46953 -1;47041 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14010 B16128.33;23339 B16128.62;24045 B16128.59;31792 B16128.3;34271 B16128.4;31792 B16128.63;34271 B16128.61;39844 B16128.65;40252 B16128.8;31906 B16128.68;34510 B16128.37;40040 B16128.11;40745 B16128.12;40040 B16128.40;40745 B16128.41;44620 B16128.66;44708 B16128.16;43921 B16128.52;44992 B16128.53;45256 B16128.19;45558 B16128.20;45256 B16128.56;45558 B16128.57;45770 B16128.23;46331 B16128.24;45800 B16128.44;45940 B16128.45;46651 B16128.27;46770 B16128.28;46651 B16128.48;46770 B16128.49;46953 B16128.31;47041 B16128.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14006 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (654977) 67108864, degreeTerms% "14006 1;14009 -1;26281 -1;29488 -1;31792 -1;34271 -1;29987 -1;35997 -1;39844 -1;40252 -1;37204 -1;39675 -1;40040 -1;40745 -1;41545 -1;44505 -1;44620 -1;44708 -1;33719 -1;41352 -1;45256 -1;45558 -1;36450 -1;42453 -1;45770 -1;46331 -1;42258 -1;46507 -1;46651 -1;46770 -1;43124 -1;46883 -1;46953 -1;47041 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14009 B16128.0;26281 B16128.1;29488 B16128.2;31792 B16128.3;34271 B16128.4;29987 B16128.5;35997 B16128.6;39844 B16128.65;40252 B16128.8;37204 B16128.9;39675 B16128.10;40040 B16128.11;40745 B16128.12;41545 B16128.13;44505 B16128.14;44620 B16128.66;44708 B16128.16;33719 B16128.17;41352 B16128.18;45256 B16128.19;45558 B16128.20;36450 B16128.21;42453 B16128.22;45770 B16128.23;46331 B16128.24;42258 B16128.25;46507 B16128.69;46651 B16128.27;46770 B16128.28;43124 B16128.29;46883 B16128.71;46953 B16128.31;47041 B16128.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (654977) 67108864, degreeTerms% "14006 1;14009 -1;26281 -1;29488 -1;31792 -1;34271 -1;29987 -1;35997 -1;39844 -1;40252 -1;37204 -1;39675 -1;40040 -1;40745 -1;41545 -1;44505 -1;44620 -1;44708 -1;33719 -1;41352 -1;45256 -1;45558 -1;36450 -1;42453 -1;45770 -1;46331 -1;42258 -1;46507 -1;46651 -1;46770 -1;43124 -1;46883 -1;46953 -1;47041 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14006 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-10493) 2097152, degreeTerms% "14006 1;14008 -1;30363 -1;31589 -1;31906 -1;34510 -1;37204 -2;39675 -2;40040 -2;40745 -2;41545 -1;44505 -1;44620 -1;44708 -1;39901 -1;45675 -1;45800 -1;45940 -1;42258 -2;46507 -2;46651 -2;46770 -2;43124 -1;46883 -1;46953 -1;47041 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14008 B16128.33;30363 B16128.34;31589 B16128.35;31906 B16128.68;34510 B16128.37;37204 B16128.9;39675 B16128.10;40040 B16128.11;40745 B16128.12;37204 B16128.38;39675 B16128.39;40040 B16128.40;40745 B16128.41;41545 B16128.13;44505 B16128.14;44620 B16128.66;44708 B16128.16;39901 B16128.42;45675 B16128.43;45800 B16128.44;45940 B16128.45;42258 B16128.25;46507 B16128.69;46651 B16128.27;46770 B16128.28;42258 B16128.46;46507 B16128.70;46651 B16128.48;46770 B16128.49;43124 B16128.29;46883 B16128.71;46953 B16128.31;47041 B16128.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14006 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (355425) 16777216, degreeTerms% "14006 1;14007 -1;30983 -1;38428 -1;43921 -1;44992 -1;33719 -2;41352 -2;45256 -2;45558 -2;36450 -1;42453 -1;45770 -1;46331 -1;39901 -1;45675 -1;45800 -1;45940 -1;42258 -2;46507 -2;46651 -2;46770 -2;43124 -1;46883 -1;46953 -1;47041 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14007 B16128.33;30983 B16128.50;38428 B16128.51;43921 B16128.52;44992 B16128.53;33719 B16128.17;41352 B16128.18;45256 B16128.19;45558 B16128.20;33719 B16128.54;41352 B16128.55;45256 B16128.56;45558 B16128.57;36450 B16128.21;42453 B16128.22;45770 B16128.23;46331 B16128.24;39901 B16128.42;45675 B16128.43;45800 B16128.44;45940 B16128.45;42258 B16128.25;46507 B16128.69;46651 B16128.27;46770 B16128.28;42258 B16128.46;46507 B16128.70;46651 B16128.48;46770 B16128.49;43124 B16128.29;46883 B16128.71;46953 B16128.31;47041 B16128.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14012 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (33897) 67108864, degreeTerms% "14012 1;14017 -1;23112 -1;24047 -1;29474 -2;34272 -2;35986 -1;40253 -1;31590 -1;34513 -1;39677 -2;40747 -2;44506 -1;44709 -1;38430 -1;44996 -1;41287 -2;45523 -2;42398 -1;46304 -1;45678 -1;45944 -1;46461 -2;46771 -2;46861 -1;47042 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14017 B16128.33;23112 B16128.58;24047 B16128.59;29474 B16128.2;34272 B16128.4;29474 B16128.60;34272 B16128.61;35986 B16128.6;40253 B16128.8;31590 B16128.35;34513 B16128.37;39677 B16128.10;40747 B16128.12;39677 B16128.39;40747 B16128.41;44506 B16128.14;44709 B16128.16;38430 B16128.51;44996 B16128.53;41287 B16128.18;45523 B16128.20;41287 B16128.55;45523 B16128.57;42398 B16128.22;46304 B16128.24;45678 B16128.43;45944 B16128.45;46461 B16128.69;46771 B16128.28;46461 B16128.70;46771 B16128.49;46861 B16128.71;47042 B16128.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14012 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (100369) 33554432, degreeTerms% "14012 1;14016 -1;23344 -1;24047 -1;31795 -2;34272 -2;39846 -1;40253 -1;31913 -1;34513 -1;40046 -2;40747 -2;44622 -1;44709 -1;43928 -1;44996 -1;45193 -2;45523 -2;45734 -1;46304 -1;45804 -1;45944 -1;46654 -2;46771 -2;46954 -1;47042 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14016 B16128.33;23344 B16128.62;24047 B16128.59;31795 B16128.3;34272 B16128.4;31795 B16128.63;34272 B16128.61;39846 B16128.65;40253 B16128.8;31913 B16128.68;34513 B16128.37;40046 B16128.11;40747 B16128.12;40046 B16128.40;40747 B16128.41;44622 B16128.66;44709 B16128.16;43928 B16128.52;44996 B16128.53;45193 B16128.19;45523 B16128.20;45193 B16128.56;45523 B16128.57;45734 B16128.23;46304 B16128.24;45804 B16128.44;45944 B16128.45;46654 B16128.27;46771 B16128.28;46654 B16128.48;46771 B16128.49;46954 B16128.31;47042 B16128.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14012 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (3619) 33554432, degreeTerms% "14012 1;14015 -1;26236 -1;29474 -1;31795 -1;34272 -1;29949 -1;35986 -1;39846 -1;40253 -1;37168 -1;39677 -1;40046 -1;40747 -1;41499 -1;44506 -1;44622 -1;44709 -1;33668 -1;41287 -1;45193 -1;45523 -1;36421 -1;42398 -1;45734 -1;46304 -1;42230 -1;46461 -1;46654 -1;46771 -1;43092 -1;46861 -1;46954 -1;47042 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14015 B16128.0;26236 B16128.1;29474 B16128.2;31795 B16128.3;34272 B16128.4;29949 B16128.5;35986 B16128.6;39846 B16128.65;40253 B16128.8;37168 B16128.9;39677 B16128.10;40046 B16128.11;40747 B16128.12;41499 B16128.13;44506 B16128.14;44622 B16128.66;44709 B16128.16;33668 B16128.17;41287 B16128.18;45193 B16128.19;45523 B16128.20;36421 B16128.21;42398 B16128.22;45734 B16128.23;46304 B16128.24;42230 B16128.72;46461 B16128.69;46654 B16128.27;46771 B16128.28;43092 B16128.29;46861 B16128.71;46954 B16128.31;47042 B16128.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (3619) 33554432, degreeTerms% "14012 1;14015 -1;26236 -1;29474 -1;31795 -1;34272 -1;29949 -1;35986 -1;39846 -1;40253 -1;37168 -1;39677 -1;40046 -1;40747 -1;41499 -1;44506 -1;44622 -1;44709 -1;33668 -1;41287 -1;45193 -1;45523 -1;36421 -1;42398 -1;45734 -1;46304 -1;42230 -1;46461 -1;46654 -1;46771 -1;43092 -1;46861 -1;46954 -1;47042 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14012 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (4269) 33554432, degreeTerms% "14012 1;14014 -1;30364 -1;31590 -1;31913 -1;34513 -1;37168 -2;39677 -2;40046 -2;40747 -2;41499 -1;44506 -1;44622 -1;44709 -1;39906 -1;45678 -1;45804 -1;45944 -1;42230 -2;46461 -2;46654 -2;46771 -2;43092 -1;46861 -1;46954 -1;47042 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14014 B16128.33;30364 B16128.34;31590 B16128.35;31913 B16128.68;34513 B16128.37;37168 B16128.9;39677 B16128.10;40046 B16128.11;40747 B16128.12;37168 B16128.38;39677 B16128.39;40046 B16128.40;40747 B16128.41;41499 B16128.13;44506 B16128.14;44622 B16128.66;44709 B16128.16;39906 B16128.42;45678 B16128.43;45804 B16128.44;45944 B16128.45;42230 B16128.72;46461 B16128.69;46654 B16128.27;46771 B16128.28;42230 B16128.73;46461 B16128.70;46654 B16128.48;46771 B16128.49;43092 B16128.29;46861 B16128.71;46954 B16128.31;47042 B16128.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14012 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-62823) 16777216, degreeTerms% "14012 1;14013 -1;30985 -1;38430 -1;43928 -1;44996 -1;33668 -2;41287 -2;45193 -2;45523 -2;36421 -1;42398 -1;45734 -1;46304 -1;39906 -1;45678 -1;45804 -1;45944 -1;42230 -2;46461 -2;46654 -2;46771 -2;43092 -1;46861 -1;46954 -1;47042 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14013 B16128.33;30985 B16128.50;38430 B16128.51;43928 B16128.52;44996 B16128.53;33668 B16128.17;41287 B16128.18;45193 B16128.19;45523 B16128.20;33668 B16128.54;41287 B16128.55;45193 B16128.56;45523 B16128.57;36421 B16128.21;42398 B16128.22;45734 B16128.23;46304 B16128.24;39906 B16128.42;45678 B16128.43;45804 B16128.44;45944 B16128.45;42230 B16128.72;46461 B16128.69;46654 B16128.27;46771 B16128.28;42230 B16128.73;46461 B16128.70;46654 B16128.48;46771 B16128.49;43092 B16128.29;46861 B16128.71;46954 B16128.31;47042 B16128.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16224
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16240

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14018 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-11457) 2097152, degreeTerms% "14018 1;14024 -1;23113 -1;24048 -1;29479 -1;34273 -1;29489 -1;34275 -1;35996 -1;40255 -1;31579 -1;34511 -1;39676 -1;40746 -1;39679 -1;40748 -1;44507 -1;44710 -1;38432 -1;44997 -1;41317 -1;45544 -1;41350 -1;45553 -1;42438 -1;46325 -1;45665 -1;45943 -1;46489 -1;46772 -1;46502 -1;46773 -1;46877 -1;47043 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14024 B16128.33;23113 B16128.58;24048 B16128.59;29479 B16128.2;34273 B16128.4;29489 B16128.60;34275 B16128.61;35996 B16128.6;40255 B16128.8;31579 B16128.35;34511 B16128.37;39676 B16128.10;40746 B16128.12;39679 B16128.39;40748 B16128.41;44507 B16128.14;44710 B16128.16;38432 B16128.51;44997 B16128.53;41317 B16128.18;45544 B16128.20;41350 B16128.55;45553 B16128.57;42438 B16128.22;46325 B16128.24;45665 B16128.43;45943 B16128.45;46489 B16128.69;46772 B16128.28;46502 B16128.70;46773 B16128.49;46877 B16128.71;47043 B16128.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14018 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-417711) 67108864, degreeTerms% "14018 1;14023 -1;23345 -1;24048 -1;31796 -1;34273 -1;31801 -1;34275 -1;39847 -1;40255 -1;31909 -1;34511 -1;40045 -1;40746 -1;40048 -1;40748 -1;44623 -1;44710 -1;43929 -1;44997 -1;45223 -1;45544 -1;45253 -1;45553 -1;45761 -1;46325 -1;45784 -1;45943 -1;46653 -1;46772 -1;46655 -1;46773 -1;46955 -1;47043 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14023 B16128.33;23345 B16128.62;24048 B16128.59;31796 B16128.3;34273 B16128.4;31801 B16128.63;34275 B16128.61;39847 B16128.65;40255 B16128.8;31909 B16128.68;34511 B16128.37;40045 B16128.11;40746 B16128.12;40048 B16128.40;40748 B16128.41;44623 B16128.66;44710 B16128.16;43929 B16128.52;44997 B16128.53;45223 B16128.19;45544 B16128.20;45253 B16128.56;45553 B16128.57;45761 B16128.23;46325 B16128.24;45784 B16128.44;45943 B16128.45;46653 B16128.27;46772 B16128.28;46655 B16128.48;46773 B16128.49;46955 B16128.31;47043 B16128.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14018 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (533859) 33554432, degreeTerms% "14018 1;14022 -1;26253 -1;29479 -1;31796 -1;34273 -1;29976 -1;35996 -1;39847 -1;40255 -1;37138 -1;39676 -1;40045 -1;40746 -1;41511 -1;44507 -1;44623 -1;44710 -1;33689 -1;41317 -1;45223 -1;45544 -1;36437 -1;42438 -1;45761 -1;46325 -1;42229 -1;46489 -1;46653 -1;46772 -1;43101 -1;46877 -1;46955 -1;47043 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14022 B16128.33;26253 B16128.1;29479 B16128.2;31796 B16128.3;34273 B16128.4;29976 B16128.5;35996 B16128.6;39847 B16128.65;40255 B16128.8;37138 B16128.9;39676 B16128.10;40045 B16128.11;40746 B16128.12;41511 B16128.13;44507 B16128.14;44623 B16128.66;44710 B16128.16;33689 B16128.17;41317 B16128.18;45223 B16128.19;45544 B16128.20;36437 B16128.21;42438 B16128.22;45761 B16128.23;46325 B16128.24;42229 B16128.25;46489 B16128.69;46653 B16128.27;46772 B16128.28;43101 B16128.29;46877 B16128.71;46955 B16128.31;47043 B16128.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14018 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (10281) 1048576, degreeTerms% "14018 1;14021 -1;26280 -1;29489 -1;31801 -1;34275 -1;29976 -1;35996 -1;39847 -1;40255 -1;37189 -1;39679 -1;40048 -1;40748 -1;41511 -1;44507 -1;44623 -1;44710 -1;33722 -1;41350 -1;45253 -1;45553 -1;36437 -1;42438 -1;45761 -1;46325 -1;42260 -1;46502 -1;46655 -1;46773 -1;43101 -1;46877 -1;46955 -1;47043 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14021 B16128.33;26280 B16128.67;29489 B16128.60;31801 B16128.63;34275 B16128.61;29976 B16128.5;35996 B16128.6;39847 B16128.65;40255 B16128.8;37189 B16128.38;39679 B16128.39;40048 B16128.40;40748 B16128.41;41511 B16128.13;44507 B16128.14;44623 B16128.66;44710 B16128.16;33722 B16128.54;41350 B16128.55;45253 B16128.56;45553 B16128.57;36437 B16128.21;42438 B16128.22;45761 B16128.23;46325 B16128.24;42260 B16128.46;46502 B16128.70;46655 B16128.48;46773 B16128.49;43101 B16128.29;46877 B16128.71;46955 B16128.31;47043 B16128.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14018 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (54549) 33554432, degreeTerms% "14018 1;14020 -1;30340 -1;31579 -1;31909 -1;34511 -1;37138 -1;39676 -1;40045 -1;40746 -1;37189 -1;39679 -1;40048 -1;40748 -1;41511 -1;44507 -1;44623 -1;44710 -1;39903 -1;45665 -1;45784 -1;45943 -1;42229 -1;46489 -1;46653 -1;46772 -1;42260 -1;46502 -1;46655 -1;46773 -1;43101 -1;46877 -1;46955 -1;47043 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14020 B16128.33;30340 B16128.34;31579 B16128.35;31909 B16128.68;34511 B16128.37;37138 B16128.9;39676 B16128.10;40045 B16128.11;40746 B16128.12;37189 B16128.38;39679 B16128.39;40048 B16128.40;40748 B16128.41;41511 B16128.13;44507 B16128.14;44623 B16128.66;44710 B16128.16;39903 B16128.42;45665 B16128.43;45784 B16128.44;45943 B16128.45;42229 B16128.25;46489 B16128.69;46653 B16128.27;46772 B16128.28;42260 B16128.46;46502 B16128.70;46655 B16128.48;46773 B16128.49;43101 B16128.29;46877 B16128.71;46955 B16128.31;47043 B16128.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14018 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (513903) 67108864, degreeTerms% "14018 1;14019 -1;30987 -1;38432 -1;43929 -1;44997 -1;33689 -1;41317 -1;45223 -1;45544 -1;33722 -1;41350 -1;45253 -1;45553 -1;36437 -1;42438 -1;45761 -1;46325 -1;39903 -1;45665 -1;45784 -1;45943 -1;42229 -1;46489 -1;46653 -1;46772 -1;42260 -1;46502 -1;46655 -1;46773 -1;43101 -1;46877 -1;46955 -1;47043 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14019 B16128.33;30987 B16128.50;38432 B16128.51;43929 B16128.52;44997 B16128.53;33689 B16128.17;41317 B16128.18;45223 B16128.19;45544 B16128.20;33722 B16128.54;41350 B16128.55;45253 B16128.56;45553 B16128.57;36437 B16128.21;42438 B16128.22;45761 B16128.23;46325 B16128.24;39903 B16128.42;45665 B16128.43;45784 B16128.44;45943 B16128.45;42229 B16128.25;46489 B16128.69;46653 B16128.27;46772 B16128.28;42260 B16128.46;46502 B16128.70;46655 B16128.48;46773 B16128.49;43101 B16128.29;46877 B16128.71;46955 B16128.31;47043 B16128.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14025 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-523299) 67108864, degreeTerms% "14025 1;14030 -1;23114 -1;24049 -1;29470 -2;34276 -2;35983 -1;40256 -1;31591 -1;34520 -1;39686 -2;40752 -2;44509 -1;44711 -1;38437 -1;45007 -1;41277 -2;45516 -2;42389 -1;46298 -1;45685 -1;45955 -1;46451 -2;46774 -2;46856 -1;47044 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14030 B16128.33;23114 B16128.58;24049 B16128.59;29470 B16128.2;34276 B16128.4;29470 B16128.60;34276 B16128.61;35983 B16128.6;40256 B16128.8;31591 B16128.35;34520 B16128.37;39686 B16128.10;40752 B16128.12;39686 B16128.39;40752 B16128.41;44509 B16128.14;44711 B16128.16;38437 B16128.51;45007 B16128.53;41277 B16128.18;45516 B16128.20;41277 B16128.55;45516 B16128.57;42389 B16128.22;46298 B16128.24;45685 B16128.43;45955 B16128.45;46451 B16128.69;46774 B16128.28;46451 B16128.70;46774 B16128.49;46856 B16128.71;47044 B16128.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14025 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-44639) 4194304, degreeTerms% "14025 1;14029 -1;23366 -1;24049 -1;31819 -2;34276 -2;39849 -1;40256 -1;31928 -1;34520 -1;40085 -2;40752 -2;44626 -1;44711 -1;43968 -1;45007 -1;45184 -2;45516 -2;45728 -1;46298 -1;45811 -1;45955 -1;46656 -2;46774 -2;46956 -1;47044 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14029 B16128.33;23366 B16128.62;24049 B16128.59;31819 B16128.3;34276 B16128.4;31819 B16128.63;34276 B16128.61;39849 B16128.7;40256 B16128.8;31928 B16128.36;34520 B16128.37;40085 B16128.11;40752 B16128.12;40085 B16128.40;40752 B16128.41;44626 B16128.15;44711 B16128.16;43968 B16128.52;45007 B16128.53;45184 B16128.19;45516 B16128.20;45184 B16128.56;45516 B16128.57;45728 B16128.23;46298 B16128.24;45811 B16128.44;45955 B16128.45;46656 B16128.74;46774 B16128.28;46656 B16128.75;46774 B16128.49;46956 B16128.31;47044 B16128.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14025 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-184593) 16777216, degreeTerms% "14025 1;14028 -1;26227 -1;29470 -1;31819 -1;34276 -1;29942 -1;35983 -1;39849 -1;40256 -1;37160 -1;39686 -1;40085 -1;40752 -1;41491 -1;44509 -1;44626 -1;44711 -1;33662 -1;41277 -1;45184 -1;45516 -1;36416 -1;42389 -1;45728 -1;46298 -1;42223 -1;46451 -1;46656 -1;46774 -1;43087 -1;46856 -1;46956 -1;47044 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14028 B16128.0;26227 B16128.1;29470 B16128.2;31819 B16128.3;34276 B16128.4;29942 B16128.5;35983 B16128.6;39849 B16128.7;40256 B16128.8;37160 B16128.9;39686 B16128.10;40085 B16128.11;40752 B16128.12;41491 B16128.13;44509 B16128.14;44626 B16128.15;44711 B16128.16;33662 B16128.17;41277 B16128.18;45184 B16128.19;45516 B16128.20;36416 B16128.21;42389 B16128.22;45728 B16128.23;46298 B16128.24;42223 B16128.72;46451 B16128.69;46656 B16128.74;46774 B16128.28;43087 B16128.29;46856 B16128.71;46956 B16128.31;47044 B16128.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-184593) 16777216, degreeTerms% "14025 1;14028 -1;26227 -1;29470 -1;31819 -1;34276 -1;29942 -1;35983 -1;39849 -1;40256 -1;37160 -1;39686 -1;40085 -1;40752 -1;41491 -1;44509 -1;44626 -1;44711 -1;33662 -1;41277 -1;45184 -1;45516 -1;36416 -1;42389 -1;45728 -1;46298 -1;42223 -1;46451 -1;46656 -1;46774 -1;43087 -1;46856 -1;46956 -1;47044 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14025 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-30625) 4194304, degreeTerms% "14025 1;14027 -1;30365 -1;31591 -1;31928 -1;34520 -1;37160 -2;39686 -2;40085 -2;40752 -2;41491 -1;44509 -1;44626 -1;44711 -1;39934 -1;45685 -1;45811 -1;45955 -1;42223 -2;46451 -2;46656 -2;46774 -2;43087 -1;46856 -1;46956 -1;47044 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14027 B16128.33;30365 B16128.34;31591 B16128.35;31928 B16128.36;34520 B16128.37;37160 B16128.9;39686 B16128.10;40085 B16128.11;40752 B16128.12;37160 B16128.38;39686 B16128.39;40085 B16128.40;40752 B16128.41;41491 B16128.13;44509 B16128.14;44626 B16128.15;44711 B16128.16;39934 B16128.42;45685 B16128.43;45811 B16128.44;45955 B16128.45;42223 B16128.72;46451 B16128.69;46656 B16128.74;46774 B16128.28;42223 B16128.73;46451 B16128.70;46656 B16128.75;46774 B16128.49;43087 B16128.29;46856 B16128.71;46956 B16128.31;47044 B16128.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14025 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-423) 32768, degreeTerms% "14025 1;14026 -1;30996 -1;38437 -1;43968 -1;45007 -1;33662 -2;41277 -2;45184 -2;45516 -2;36416 -1;42389 -1;45728 -1;46298 -1;39934 -1;45685 -1;45811 -1;45955 -1;42223 -2;46451 -2;46656 -2;46774 -2;43087 -1;46856 -1;46956 -1;47044 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14026 B16128.33;30996 B16128.50;38437 B16128.51;43968 B16128.52;45007 B16128.53;33662 B16128.17;41277 B16128.18;45184 B16128.19;45516 B16128.20;33662 B16128.54;41277 B16128.55;45184 B16128.56;45516 B16128.57;36416 B16128.21;42389 B16128.22;45728 B16128.23;46298 B16128.24;39934 B16128.42;45685 B16128.43;45811 B16128.44;45955 B16128.45;42223 B16128.72;46451 B16128.69;46656 B16128.74;46774 B16128.28;42223 B16128.73;46451 B16128.70;46656 B16128.75;46774 B16128.49;43087 B16128.29;46856 B16128.71;46956 B16128.31;47044 B16128.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14031 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (20635) 67108864, degreeTerms% "14031 1;14037 -1;23115 -1;24050 -1;29471 -1;34277 -1;29475 -1;34279 -1;35985 -1;40258 -1;31580 -1;34517 -1;39682 -1;40750 -1;39688 -1;40754 -1;44510 -1;44713 -1;38439 -1;45008 -1;41280 -1;45519 -1;41286 -1;45521 -1;42393 -1;46301 -1;45669 -1;45954 -1;46454 -1;46775 -1;46457 -1;46776 -1;46858 -1;47045 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14037 B16128.33;23115 B16128.58;24050 B16128.59;29471 B16128.2;34277 B16128.4;29475 B16128.60;34279 B16128.61;35985 B16128.6;40258 B16128.8;31580 B16128.35;34517 B16128.37;39682 B16128.10;40750 B16128.12;39688 B16128.39;40754 B16128.41;44510 B16128.14;44713 B16128.16;38439 B16128.51;45008 B16128.53;41280 B16128.18;45519 B16128.20;41286 B16128.55;45521 B16128.57;42393 B16128.22;46301 B16128.24;45669 B16128.43;45954 B16128.45;46454 B16128.69;46775 B16128.28;46457 B16128.70;46776 B16128.49;46858 B16128.71;47045 B16128.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14031 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-72221) 67108864, degreeTerms% "14031 1;14036 -1;23367 -1;24050 -1;31820 -1;34277 -1;31825 -1;34279 -1;39850 -1;40258 -1;31924 -1;34517 -1;40081 -1;40750 -1;40087 -1;40754 -1;44627 -1;44713 -1;43969 -1;45008 -1;45187 -1;45519 -1;45192 -1;45521 -1;45731 -1;46301 -1;45792 -1;45954 -1;46657 -1;46775 -1;46658 -1;46776 -1;46957 -1;47045 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14036 B16128.33;23367 B16128.62;24050 B16128.59;31820 B16128.3;34277 B16128.4;31825 B16128.63;34279 B16128.61;39850 B16128.65;40258 B16128.8;31924 B16128.68;34517 B16128.37;40081 B16128.11;40750 B16128.12;40087 B16128.40;40754 B16128.41;44627 B16128.66;44713 B16128.16;43969 B16128.52;45008 B16128.53;45187 B16128.19;45519 B16128.20;45192 B16128.56;45521 B16128.57;45731 B16128.23;46301 B16128.24;45792 B16128.44;45954 B16128.45;46657 B16128.27;46775 B16128.28;46658 B16128.75;46776 B16128.49;46957 B16128.31;47045 B16128.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14031 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (162441) 33554432, degreeTerms% "14031 1;14035 -1;26229 -1;29471 -1;31820 -1;34277 -1;29945 -1;35985 -1;39850 -1;40258 -1;37130 -1;39682 -1;40081 -1;40750 -1;41492 -1;44510 -1;44627 -1;44713 -1;33664 -1;41280 -1;45187 -1;45519 -1;36418 -1;42393 -1;45731 -1;46301 -1;42224 -1;46454 -1;46657 -1;46775 -1;43088 -1;46858 -1;46957 -1;47045 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14035 B16128.33;26229 B16128.1;29471 B16128.2;31820 B16128.3;34277 B16128.4;29945 B16128.5;35985 B16128.6;39850 B16128.65;40258 B16128.8;37130 B16128.9;39682 B16128.10;40081 B16128.11;40750 B16128.12;41492 B16128.13;44510 B16128.14;44627 B16128.66;44713 B16128.16;33664 B16128.17;41280 B16128.18;45187 B16128.19;45519 B16128.20;36418 B16128.21;42393 B16128.22;45731 B16128.23;46301 B16128.24;42224 B16128.72;46454 B16128.69;46657 B16128.27;46775 B16128.28;43088 B16128.29;46858 B16128.71;46957 B16128.31;47045 B16128.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14031 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (451383) 67108864, degreeTerms% "14031 1;14034 -1;26235 -1;29475 -1;31825 -1;34279 -1;29945 -1;35985 -1;39850 -1;40258 -1;37163 -1;39688 -1;40087 -1;40754 -1;41492 -1;44510 -1;44627 -1;44713 -1;33671 -1;41286 -1;45192 -1;45521 -1;36418 -1;42393 -1;45731 -1;46301 -1;42231 -1;46457 -1;46658 -1;46776 -1;43088 -1;46858 -1;46957 -1;47045 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14034 B16128.33;26235 B16128.67;29475 B16128.60;31825 B16128.63;34279 B16128.61;29945 B16128.5;35985 B16128.6;39850 B16128.65;40258 B16128.8;37163 B16128.38;39688 B16128.39;40087 B16128.40;40754 B16128.41;41492 B16128.13;44510 B16128.14;44627 B16128.66;44713 B16128.16;33671 B16128.54;41286 B16128.55;45192 B16128.56;45521 B16128.57;36418 B16128.21;42393 B16128.22;45731 B16128.23;46301 B16128.24;42231 B16128.73;46457 B16128.70;46658 B16128.75;46776 B16128.49;43088 B16128.29;46858 B16128.71;46957 B16128.31;47045 B16128.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16240
end
