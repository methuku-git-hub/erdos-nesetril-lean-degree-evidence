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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask06015
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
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
public import ENReplay.Keys.P045
public import ENReplay.Keys.P062

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows16256

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14031 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (415711) 67108864, degreeTerms% "14031 1;14033 -1;30341 -1;31580 -1;31924 -1;34517 -1;37130 -1;39682 -1;40081 -1;40750 -1;37163 -1;39688 -1;40087 -1;40754 -1;41492 -1;44510 -1;44627 -1;44713 -1;39920 -1;45669 -1;45792 -1;45954 -1;42224 -1;46454 -1;46657 -1;46775 -1;42231 -1;46457 -1;46658 -1;46776 -1;43088 -1;46858 -1;46957 -1;47045 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14033 B16128.33;30341 B16128.34;31580 B16128.35;31924 B16128.68;34517 B16128.37;37130 B16128.9;39682 B16128.10;40081 B16128.11;40750 B16128.12;37163 B16128.38;39688 B16128.39;40087 B16128.40;40754 B16128.41;41492 B16128.13;44510 B16128.14;44627 B16128.66;44713 B16128.16;39920 B16128.42;45669 B16128.43;45792 B16128.44;45954 B16128.45;42224 B16128.72;46454 B16128.69;46657 B16128.27;46775 B16128.28;42231 B16128.73;46457 B16128.70;46658 B16128.75;46776 B16128.49;43088 B16128.29;46858 B16128.71;46957 B16128.31;47045 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14031 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-695147) 67108864, degreeTerms% "14031 1;14032 -1;30998 -1;38439 -1;43969 -1;45008 -1;33664 -1;41280 -1;45187 -1;45519 -1;33671 -1;41286 -1;45192 -1;45521 -1;36418 -1;42393 -1;45731 -1;46301 -1;39920 -1;45669 -1;45792 -1;45954 -1;42224 -1;46454 -1;46657 -1;46775 -1;42231 -1;46457 -1;46658 -1;46776 -1;43088 -1;46858 -1;46957 -1;47045 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14032 B16128.33;30998 B16128.50;38439 B16128.51;43969 B16128.52;45008 B16128.53;33664 B16128.17;41280 B16128.18;45187 B16128.19;45519 B16128.20;33671 B16128.54;41286 B16128.55;45192 B16128.56;45521 B16128.57;36418 B16128.21;42393 B16128.22;45731 B16128.23;46301 B16128.24;39920 B16128.42;45669 B16128.43;45792 B16128.44;45954 B16128.45;42224 B16128.72;46454 B16128.69;46657 B16128.27;46775 B16128.28;42231 B16128.73;46457 B16128.70;46658 B16128.75;46776 B16128.49;43088 B16128.29;46858 B16128.71;46957 B16128.31;47045 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14038 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (187641) 67108864, degreeTerms% "14038 1;14044 -1;23116 -1;24051 -1;29476 -1;34280 -1;29490 -1;34285 -1;35992 -1;40263 -1;31574 -1;34514 -1;39681 -1;40749 -1;39693 -1;40756 -1;44512 -1;44715 -1;38444 -1;45009 -1;41310 -1;45540 -1;41349 -1;45551 -1;42432 -1;46321 -1;45662 -1;45952 -1;46483 -1;46777 -1;46499 -1;46779 -1;46872 -1;47046 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14044 B16128.33;23116 B16128.58;24051 B16128.59;29476 B16128.2;34280 B16128.4;29490 B16128.60;34285 B16128.61;35992 B16128.6;40263 B16128.8;31574 B16128.35;34514 B16128.37;39681 B16128.10;40749 B16128.12;39693 B16128.39;40756 B16128.41;44512 B16128.14;44715 B16128.16;38444 B16128.51;45009 B16128.53;41310 B16128.18;45540 B16128.20;41349 B16128.55;45551 B16128.57;42432 B16128.22;46321 B16128.24;45662 B16128.43;45952 B16128.45;46483 B16128.69;46777 B16128.28;46499 B16128.70;46779 B16128.49;46872 B16128.71;47046 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14038 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (229697) 33554432, degreeTerms% "14038 1;14043 -1;23368 -1;24051 -1;31826 -1;34280 -1;31846 -1;34285 -1;39851 -1;40263 -1;31918 -1;34514 -1;40080 -1;40749 -1;40092 -1;40756 -1;44629 -1;44715 -1;43970 -1;45009 -1;45217 -1;45540 -1;45252 -1;45551 -1;45757 -1;46321 -1;45781 -1;45952 -1;46656 -1;46777 -1;46659 -1;46779 -1;46958 -1;47046 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14043 B16128.33;23368 B16128.62;24051 B16128.59;31826 B16128.3;34280 B16128.4;31846 B16128.63;34285 B16128.61;39851 B16128.65;40263 B16128.8;31918 B16128.68;34514 B16128.37;40080 B16128.11;40749 B16128.12;40092 B16128.40;40756 B16128.41;44629 B16128.66;44715 B16128.16;43970 B16128.52;45009 B16128.53;45217 B16128.19;45540 B16128.20;45252 B16128.56;45551 B16128.57;45757 B16128.23;46321 B16128.24;45781 B16128.44;45952 B16128.45;46656 B16128.27;46777 B16128.28;46659 B16128.48;46779 B16128.49;46958 B16128.31;47046 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14038 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-465521) 67108864, degreeTerms% "14038 1;14042 -1;26246 -1;29476 -1;31826 -1;34280 -1;29970 -1;35992 -1;39851 -1;40263 -1;37127 -1;39681 -1;40080 -1;40749 -1;41500 -1;44512 -1;44629 -1;44715 -1;33685 -1;41310 -1;45217 -1;45540 -1;36432 -1;42432 -1;45757 -1;46321 -1;42223 -1;46483 -1;46656 -1;46777 -1;43094 -1;46872 -1;46958 -1;47046 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14042 B16128.33;26246 B16128.1;29476 B16128.2;31826 B16128.3;34280 B16128.4;29970 B16128.5;35992 B16128.6;39851 B16128.65;40263 B16128.8;37127 B16128.9;39681 B16128.10;40080 B16128.11;40749 B16128.12;41500 B16128.13;44512 B16128.14;44629 B16128.66;44715 B16128.16;33685 B16128.17;41310 B16128.18;45217 B16128.19;45540 B16128.20;36432 B16128.21;42432 B16128.22;45757 B16128.23;46321 B16128.24;42223 B16128.25;46483 B16128.69;46656 B16128.27;46777 B16128.28;43094 B16128.29;46872 B16128.71;46958 B16128.31;47046 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14038 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (2647) 16777216, degreeTerms% "14038 1;14041 -1;26279 -1;29490 -1;31846 -1;34285 -1;29970 -1;35992 -1;39851 -1;40263 -1;37184 -1;39693 -1;40092 -1;40756 -1;41500 -1;44512 -1;44629 -1;44715 -1;33734 -1;41349 -1;45252 -1;45551 -1;36432 -1;42432 -1;45757 -1;46321 -1;42265 -1;46499 -1;46659 -1;46779 -1;43094 -1;46872 -1;46958 -1;47046 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14041 B16128.33;26279 B16128.67;29490 B16128.60;31846 B16128.63;34285 B16128.61;29970 B16128.5;35992 B16128.6;39851 B16128.65;40263 B16128.8;37184 B16128.38;39693 B16128.39;40092 B16128.40;40756 B16128.41;41500 B16128.13;44512 B16128.14;44629 B16128.66;44715 B16128.16;33734 B16128.54;41349 B16128.55;45252 B16128.56;45551 B16128.57;36432 B16128.21;42432 B16128.22;45757 B16128.23;46321 B16128.24;42265 B16128.73;46499 B16128.70;46659 B16128.48;46779 B16128.49;43094 B16128.29;46872 B16128.71;46958 B16128.31;47046 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14038 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (138241) 16777216, degreeTerms% "14038 1;14040 -1;30332 -1;31574 -1;31918 -1;34514 -1;37127 -1;39681 -1;40080 -1;40749 -1;37184 -1;39693 -1;40092 -1;40756 -1;41500 -1;44512 -1;44629 -1;44715 -1;39916 -1;45662 -1;45781 -1;45952 -1;42223 -1;46483 -1;46656 -1;46777 -1;42265 -1;46499 -1;46659 -1;46779 -1;43094 -1;46872 -1;46958 -1;47046 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14040 B16128.33;30332 B16128.34;31574 B16128.35;31918 B16128.68;34514 B16128.37;37127 B16128.9;39681 B16128.10;40080 B16128.11;40749 B16128.12;37184 B16128.38;39693 B16128.39;40092 B16128.40;40756 B16128.41;41500 B16128.13;44512 B16128.14;44629 B16128.66;44715 B16128.16;39916 B16128.42;45662 B16128.43;45781 B16128.44;45952 B16128.45;42223 B16128.25;46483 B16128.69;46656 B16128.27;46777 B16128.28;42265 B16128.73;46499 B16128.70;46659 B16128.48;46779 B16128.49;43094 B16128.29;46872 B16128.71;46958 B16128.31;47046 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14038 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (101475) 67108864, degreeTerms% "14038 1;14039 -1;31008 -1;38444 -1;43970 -1;45009 -1;33685 -1;41310 -1;45217 -1;45540 -1;33734 -1;41349 -1;45252 -1;45551 -1;36432 -1;42432 -1;45757 -1;46321 -1;39916 -1;45662 -1;45781 -1;45952 -1;42223 -1;46483 -1;46656 -1;46777 -1;42265 -1;46499 -1;46659 -1;46779 -1;43094 -1;46872 -1;46958 -1;47046 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14039 B16128.33;31008 B16128.50;38444 B16128.51;43970 B16128.52;45009 B16128.53;33685 B16128.17;41310 B16128.18;45217 B16128.19;45540 B16128.20;33734 B16128.54;41349 B16128.55;45252 B16128.56;45551 B16128.57;36432 B16128.21;42432 B16128.22;45757 B16128.23;46321 B16128.24;39916 B16128.42;45662 B16128.43;45781 B16128.44;45952 B16128.45;42223 B16128.25;46483 B16128.69;46656 B16128.27;46777 B16128.28;42265 B16128.73;46499 B16128.70;46659 B16128.48;46779 B16128.49;43094 B16128.29;46872 B16128.71;46958 B16128.31;47046 B16128.32"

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
  DegreeReuse.fromVerified 4 ⟨6014, (2, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14045 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-548491) 16777216, degreeTerms% "14045 1;14050 -1;23117 -1;24052 -1;29480 -2;34282 -2;35994 -1;40264 -1;31575 -1;34515 -1;39684 -2;40751 -2;44514 -1;44716 -1;38445 -1;45010 -1;41316 -2;45542 -2;42433 -1;46322 -1;45663 -1;45953 -1;46485 -2;46778 -2;46874 -1;47047 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14050 B16128.33;23117 B16128.58;24052 B16128.59;29480 B16128.2;34282 B16128.4;29480 B16128.60;34282 B16128.61;35994 B16128.6;40264 B16128.8;31575 B16128.35;34515 B16128.37;39684 B16128.10;40751 B16128.12;39684 B16128.39;40751 B16128.41;44514 B16128.14;44716 B16128.16;38445 B16128.51;45010 B16128.53;41316 B16128.18;45542 B16128.20;41316 B16128.55;45542 B16128.57;42433 B16128.22;46322 B16128.24;45663 B16128.43;45953 B16128.45;46485 B16128.69;46778 B16128.28;46485 B16128.70;46778 B16128.49;46874 B16128.71;47047 B16128.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (2, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14045 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2343969) 67108864, degreeTerms% "14045 1;14049 -1;23369 -1;24052 -1;31831 -2;34282 -2;39853 -1;40264 -1;31919 -1;34515 -1;40083 -2;40751 -2;44631 -1;44716 -1;43971 -1;45010 -1;45222 -2;45542 -2;45758 -1;46322 -1;45782 -1;45953 -1;46658 -2;46778 -2;46959 -1;47047 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14049 B16128.33;23369 B16128.62;24052 B16128.59;31831 B16128.3;34282 B16128.4;31831 B16128.63;34282 B16128.61;39853 B16128.65;40264 B16128.8;31919 B16128.68;34515 B16128.37;40083 B16128.11;40751 B16128.12;40083 B16128.40;40751 B16128.41;44631 B16128.66;44716 B16128.16;43971 B16128.52;45010 B16128.53;45222 B16128.19;45542 B16128.20;45222 B16128.56;45542 B16128.57;45758 B16128.23;46322 B16128.24;45782 B16128.44;45953 B16128.45;46658 B16128.27;46778 B16128.28;46658 B16128.48;46778 B16128.49;46959 B16128.31;47047 B16128.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (2, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14045 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-31739) 1048576, degreeTerms% "14045 1;14048 -1;26252 -1;29480 -1;31831 -1;34282 -1;29972 -1;35994 -1;39853 -1;40264 -1;37133 -1;39684 -1;40083 -1;40751 -1;41504 -1;44514 -1;44631 -1;44716 -1;33692 -1;41316 -1;45222 -1;45542 -1;36434 -1;42433 -1;45758 -1;46322 -1;42231 -1;46485 -1;46658 -1;46778 -1;43097 -1;46874 -1;46959 -1;47047 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14048 B16128.0;26252 B16128.1;29480 B16128.2;31831 B16128.3;34282 B16128.4;29972 B16128.5;35994 B16128.6;39853 B16128.65;40264 B16128.8;37133 B16128.9;39684 B16128.10;40083 B16128.11;40751 B16128.12;41504 B16128.13;44514 B16128.14;44631 B16128.66;44716 B16128.16;33692 B16128.17;41316 B16128.18;45222 B16128.19;45542 B16128.20;36434 B16128.21;42433 B16128.22;45758 B16128.23;46322 B16128.24;42231 B16128.25;46485 B16128.69;46658 B16128.27;46778 B16128.28;43097 B16128.29;46874 B16128.71;46959 B16128.31;47047 B16128.32"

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

noncomputable def row11 : WeightedRow := ⟨mkRat (-31739) 1048576, degreeTerms% "14045 1;14048 -1;26252 -1;29480 -1;31831 -1;34282 -1;29972 -1;35994 -1;39853 -1;40264 -1;37133 -1;39684 -1;40083 -1;40751 -1;41504 -1;44514 -1;44631 -1;44716 -1;33692 -1;41316 -1;45222 -1;45542 -1;36434 -1;42433 -1;45758 -1;46322 -1;42231 -1;46485 -1;46658 -1;46778 -1;43097 -1;46874 -1;46959 -1;47047 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (2, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14045 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-792041) 33554432, degreeTerms% "14045 1;14047 -1;30333 -1;31575 -1;31919 -1;34515 -1;37133 -2;39684 -2;40083 -2;40751 -2;41504 -1;44514 -1;44631 -1;44716 -1;39917 -1;45663 -1;45782 -1;45953 -1;42231 -2;46485 -2;46658 -2;46778 -2;43097 -1;46874 -1;46959 -1;47047 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14047 B16128.33;30333 B16128.34;31575 B16128.35;31919 B16128.68;34515 B16128.37;37133 B16128.9;39684 B16128.10;40083 B16128.11;40751 B16128.12;37133 B16128.38;39684 B16128.39;40083 B16128.40;40751 B16128.41;41504 B16128.13;44514 B16128.14;44631 B16128.66;44716 B16128.16;39917 B16128.42;45663 B16128.43;45782 B16128.44;45953 B16128.45;42231 B16128.25;46485 B16128.69;46658 B16128.27;46778 B16128.28;42231 B16128.46;46485 B16128.70;46658 B16128.48;46778 B16128.49;43097 B16128.29;46874 B16128.71;46959 B16128.31;47047 B16128.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6014, (2, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14045 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2190297) 67108864, degreeTerms% "14045 1;14046 -1;31010 -1;38445 -1;43971 -1;45010 -1;33692 -2;41316 -2;45222 -2;45542 -2;36434 -1;42433 -1;45758 -1;46322 -1;39917 -1;45663 -1;45782 -1;45953 -1;42231 -2;46485 -2;46658 -2;46778 -2;43097 -1;46874 -1;46959 -1;47047 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14046 B16128.33;31010 B16128.50;38445 B16128.51;43971 B16128.52;45010 B16128.53;33692 B16128.17;41316 B16128.18;45222 B16128.19;45542 B16128.20;33692 B16128.54;41316 B16128.55;45222 B16128.56;45542 B16128.57;36434 B16128.21;42433 B16128.22;45758 B16128.23;46322 B16128.24;39917 B16128.42;45663 B16128.43;45782 B16128.44;45953 B16128.45;42231 B16128.25;46485 B16128.69;46658 B16128.27;46778 B16128.28;42231 B16128.46;46485 B16128.70;46658 B16128.48;46778 B16128.49;43097 B16128.29;46874 B16128.71;46959 B16128.31;47047 B16128.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06014.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14051 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1675313) 67108864, degreeTerms% "14051 1;14056 -1;23118 -1;24053 -1;29582 -2;34286 -2;36105 -1;40265 -1;31592 -1;34521 -1;39696 -2;40758 -2;44518 -1;44717 -1;38683 -1;45011 -1;41767 -2;45561 -2;43036 -1;46332 -1;45686 -1;45956 -1;46508 -2;46780 -2;46972 -1;47110 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14056 B16128.86;23118 B16128.87;24053 B16128.88;29582 B16128.89;34286 B16128.90;29582 B16128.91;34286 B16128.92;36105 B16128.93;40265 B16128.94;31592 B16128.95;34521 B16128.96;39696 B16128.97;40758 B16128.98;39696 B16128.99;40758 B16128.100;44518 B16128.101;44717 B16128.102;38683 B16128.103;45011 B16128.104;41767 B16128.105;45561 B16128.106;41767 B16128.107;45561 B16128.108;43036 B16128.109;46332 B16128.110;45686 B16128.111;45956 B16128.112;46508 B16128.113;46780 B16128.114;46508 B16128.115;46780 B16128.116;46972 B16128.117;47110 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14051 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1420891) 67108864, degreeTerms% "14051 1;14055 -1;23370 -1;24053 -1;31847 -2;34286 -2;39855 -1;40265 -1;31929 -1;34521 -1;40095 -2;40758 -2;44635 -1;44717 -1;43982 -1;45011 -1;45369 -2;45561 -2;46271 -1;46332 -1;45812 -1;45956 -1;46660 -2;46780 -2;47048 -1;47110 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14055 B16128.86;23370 B16128.119;24053 B16128.88;31847 B16128.120;34286 B16128.90;31847 B16128.121;34286 B16128.92;39855 B16128.122;40265 B16128.94;31929 B16128.123;34521 B16128.96;40095 B16128.124;40758 B16128.98;40095 B16128.125;40758 B16128.100;44635 B16128.126;44717 B16128.102;43982 B16128.127;45011 B16128.104;45369 B16128.128;45561 B16128.106;45369 B16128.129;45561 B16128.108;46271 B16128.130;46332 B16128.110;45812 B16128.131;45956 B16128.112;46660 B16128.132;46780 B16128.114;46660 B16128.133;46780 B16128.116;47048 B16128.134;47110 B16128.118"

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

end EN.Certificate.ReplayDegreeRows.Rows16256
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16272

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14051 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-590265) 33554432, degreeTerms% "14051 1;14054 -1;26955 -1;29582 -1;31847 -1;34286 -1;33922 -1;36105 -1;39855 -1;40265 -1;38747 -1;39696 -1;40095 -1;40758 -1;44229 -1;44518 -1;44635 -1;44717 -1;39686 -1;41767 -1;45369 -1;45561 -1;42444 -1;43036 -1;46271 -1;46332 -1;46451 -1;46508 -1;46660 -1;46780 -1;46884 -1;46972 -1;47048 -1;47110 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14054 B16128.135;26955 B16128.136;29582 B16128.89;31847 B16128.120;34286 B16128.90;33922 B16128.137;36105 B16128.93;39855 B16128.122;40265 B16128.94;38747 B16128.138;39696 B16128.97;40095 B16128.124;40758 B16128.98;44229 B16128.139;44518 B16128.101;44635 B16128.126;44717 B16128.102;39686 B16128.140;41767 B16128.105;45369 B16128.128;45561 B16128.106;42444 B16128.141;43036 B16128.109;46271 B16128.130;46332 B16128.110;46451 B16128.142;46508 B16128.113;46660 B16128.132;46780 B16128.114;46884 B16128.143;46972 B16128.117;47048 B16128.134;47110 B16128.118"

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

noncomputable def row1 : WeightedRow := ⟨mkRat (-590265) 33554432, degreeTerms% "14051 1;14054 -1;26955 -1;29582 -1;31847 -1;34286 -1;33922 -1;36105 -1;39855 -1;40265 -1;38747 -1;39696 -1;40095 -1;40758 -1;44229 -1;44518 -1;44635 -1;44717 -1;39686 -1;41767 -1;45369 -1;45561 -1;42444 -1;43036 -1;46271 -1;46332 -1;46451 -1;46508 -1;46660 -1;46780 -1;46884 -1;46972 -1;47048 -1;47110 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14051 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-651439) 33554432, degreeTerms% "14051 1;14053 -1;30803 -1;31592 -1;31929 -1;34521 -1;38747 -2;39696 -2;40095 -2;40758 -2;44229 -1;44518 -1;44635 -1;44717 -1;44387 -1;45686 -1;45812 -1;45956 -1;46451 -2;46508 -2;46660 -2;46780 -2;46884 -1;46972 -1;47048 -1;47110 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14053 B16128.86;30803 B16128.144;31592 B16128.95;31929 B16128.123;34521 B16128.96;38747 B16128.138;39696 B16128.97;40095 B16128.124;40758 B16128.98;38747 B16128.145;39696 B16128.99;40095 B16128.125;40758 B16128.100;44229 B16128.139;44518 B16128.101;44635 B16128.126;44717 B16128.102;44387 B16128.146;45686 B16128.111;45812 B16128.131;45956 B16128.112;46451 B16128.142;46508 B16128.113;46660 B16128.132;46780 B16128.114;46451 B16128.147;46508 B16128.115;46660 B16128.133;46780 B16128.116;46884 B16128.143;46972 B16128.117;47048 B16128.134;47110 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14051 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1021387) 67108864, degreeTerms% "14051 1;14052 -1;37906 -1;38683 -1;43982 -1;45011 -1;39686 -2;41767 -2;45369 -2;45561 -2;42444 -1;43036 -1;46271 -1;46332 -1;44387 -1;45686 -1;45812 -1;45956 -1;46451 -2;46508 -2;46660 -2;46780 -2;46884 -1;46972 -1;47048 -1;47110 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14052 B16128.86;37906 B16128.148;38683 B16128.103;43982 B16128.127;45011 B16128.104;39686 B16128.140;41767 B16128.105;45369 B16128.128;45561 B16128.106;39686 B16128.149;41767 B16128.107;45369 B16128.129;45561 B16128.108;42444 B16128.141;43036 B16128.109;46271 B16128.130;46332 B16128.110;44387 B16128.146;45686 B16128.111;45812 B16128.131;45956 B16128.112;46451 B16128.142;46508 B16128.113;46660 B16128.132;46780 B16128.114;46451 B16128.147;46508 B16128.115;46660 B16128.133;46780 B16128.116;46884 B16128.143;46972 B16128.117;47048 B16128.134;47110 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14057 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1130991) 67108864, degreeTerms% "14057 1;14063 -1;23119 -1;24054 -1;29570 -1;34287 -1;29583 -1;34288 -1;36096 -1;40266 -1;31594 -1;34523 -1;39697 -1;40759 -1;39699 -1;40761 -1;44519 -1;44718 -1;38673 -1;45013 -1;41731 -1;45563 -1;41744 -1;45564 -1;43021 -1;46334 -1;45689 -1;45959 -1;46510 -1;46782 -1;46512 -1;46784 -1;46973 -1;47111 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14063 B16128.86;23119 B16128.87;24054 B16128.88;29570 B16128.89;34287 B16128.90;29583 B16128.91;34288 B16128.92;36096 B16128.93;40266 B16128.94;31594 B16128.95;34523 B16128.96;39697 B16128.97;40759 B16128.98;39699 B16128.99;40761 B16128.100;44519 B16128.101;44718 B16128.102;38673 B16128.103;45013 B16128.104;41731 B16128.105;45563 B16128.106;41744 B16128.107;45564 B16128.108;43021 B16128.109;46334 B16128.150;45689 B16128.111;45959 B16128.112;46510 B16128.113;46782 B16128.114;46512 B16128.115;46784 B16128.116;46973 B16128.117;47111 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14057 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1122117) 67108864, degreeTerms% "14057 1;14062 -1;23374 -1;24054 -1;31852 -1;34287 -1;31853 -1;34288 -1;39856 -1;40266 -1;31934 -1;34523 -1;40100 -1;40759 -1;40102 -1;40761 -1;44636 -1;44718 -1;43987 -1;45013 -1;45349 -1;45563 -1;45357 -1;45564 -1;46258 -1;46334 -1;45814 -1;45959 -1;46661 -1;46782 -1;46663 -1;46784 -1;47049 -1;47111 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14062 B16128.86;23374 B16128.119;24054 B16128.88;31852 B16128.120;34287 B16128.90;31853 B16128.121;34288 B16128.92;39856 B16128.122;40266 B16128.94;31934 B16128.123;34523 B16128.96;40100 B16128.124;40759 B16128.98;40102 B16128.125;40761 B16128.100;44636 B16128.126;44718 B16128.102;43987 B16128.127;45013 B16128.104;45349 B16128.128;45563 B16128.106;45357 B16128.129;45564 B16128.108;46258 B16128.130;46334 B16128.150;45814 B16128.131;45959 B16128.112;46661 B16128.132;46782 B16128.114;46663 B16128.133;46784 B16128.116;47049 B16128.134;47111 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14057 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-726503) 67108864, degreeTerms% "14057 1;14061 -1;26910 -1;29570 -1;31852 -1;34287 -1;33894 -1;36096 -1;39856 -1;40266 -1;38748 -1;39697 -1;40100 -1;40759 -1;44230 -1;44519 -1;44636 -1;44718 -1;39614 -1;41731 -1;45349 -1;45563 -1;42408 -1;43021 -1;46258 -1;46334 -1;46452 -1;46510 -1;46661 -1;46782 -1;46885 -1;46973 -1;47049 -1;47111 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14061 B16128.86;26910 B16128.136;29570 B16128.89;31852 B16128.120;34287 B16128.90;33894 B16128.137;36096 B16128.93;39856 B16128.122;40266 B16128.94;38748 B16128.138;39697 B16128.97;40100 B16128.124;40759 B16128.98;44230 B16128.139;44519 B16128.101;44636 B16128.126;44718 B16128.102;39614 B16128.140;41731 B16128.105;45349 B16128.128;45563 B16128.106;42408 B16128.141;43021 B16128.109;46258 B16128.130;46334 B16128.150;46452 B16128.142;46510 B16128.113;46661 B16128.132;46782 B16128.114;46885 B16128.143;46973 B16128.117;47049 B16128.134;47111 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14057 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-312633) 16777216, degreeTerms% "14057 1;14060 -1;26956 -1;29583 -1;31853 -1;34288 -1;33894 -1;36096 -1;39856 -1;40266 -1;38750 -1;39699 -1;40102 -1;40761 -1;44230 -1;44519 -1;44636 -1;44718 -1;39682 -1;41744 -1;45357 -1;45564 -1;42408 -1;43021 -1;46258 -1;46334 -1;46454 -1;46512 -1;46663 -1;46784 -1;46885 -1;46973 -1;47049 -1;47111 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14060 B16128.86;26956 B16128.151;29583 B16128.91;31853 B16128.121;34288 B16128.92;33894 B16128.137;36096 B16128.93;39856 B16128.122;40266 B16128.94;38750 B16128.145;39699 B16128.99;40102 B16128.125;40761 B16128.100;44230 B16128.139;44519 B16128.101;44636 B16128.126;44718 B16128.102;39682 B16128.149;41744 B16128.107;45357 B16128.129;45564 B16128.108;42408 B16128.141;43021 B16128.109;46258 B16128.130;46334 B16128.150;46454 B16128.147;46512 B16128.115;46663 B16128.133;46784 B16128.116;46885 B16128.143;46973 B16128.117;47049 B16128.134;47111 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14057 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-210263) 16777216, degreeTerms% "14057 1;14059 -1;30804 -1;31594 -1;31934 -1;34523 -1;38748 -1;39697 -1;40100 -1;40759 -1;38750 -1;39699 -1;40102 -1;40761 -1;44230 -1;44519 -1;44636 -1;44718 -1;44388 -1;45689 -1;45814 -1;45959 -1;46452 -1;46510 -1;46661 -1;46782 -1;46454 -1;46512 -1;46663 -1;46784 -1;46885 -1;46973 -1;47049 -1;47111 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14059 B16128.86;30804 B16128.144;31594 B16128.95;31934 B16128.123;34523 B16128.96;38748 B16128.138;39697 B16128.97;40100 B16128.124;40759 B16128.98;38750 B16128.145;39699 B16128.99;40102 B16128.125;40761 B16128.100;44230 B16128.139;44519 B16128.101;44636 B16128.126;44718 B16128.102;44388 B16128.146;45689 B16128.111;45814 B16128.131;45959 B16128.112;46452 B16128.142;46510 B16128.113;46661 B16128.132;46782 B16128.114;46454 B16128.147;46512 B16128.115;46663 B16128.133;46784 B16128.116;46885 B16128.143;46973 B16128.117;47049 B16128.134;47111 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14057 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1061791) 67108864, degreeTerms% "14057 1;14058 -1;37899 -1;38673 -1;43987 -1;45013 -1;39614 -1;41731 -1;45349 -1;45563 -1;39682 -1;41744 -1;45357 -1;45564 -1;42408 -1;43021 -1;46258 -1;46334 -1;44388 -1;45689 -1;45814 -1;45959 -1;46452 -1;46510 -1;46661 -1;46782 -1;46454 -1;46512 -1;46663 -1;46784 -1;46885 -1;46973 -1;47049 -1;47111 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14058 B16128.86;37899 B16128.148;38673 B16128.103;43987 B16128.127;45013 B16128.104;39614 B16128.140;41731 B16128.105;45349 B16128.128;45563 B16128.106;39682 B16128.149;41744 B16128.107;45357 B16128.129;45564 B16128.108;42408 B16128.141;43021 B16128.109;46258 B16128.130;46334 B16128.150;44388 B16128.146;45689 B16128.111;45814 B16128.131;45959 B16128.112;46452 B16128.142;46510 B16128.113;46661 B16128.132;46782 B16128.114;46454 B16128.147;46512 B16128.115;46663 B16128.133;46784 B16128.116;46885 B16128.143;46973 B16128.117;47049 B16128.134;47111 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14064 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-576663) 33554432, degreeTerms% "14064 1;14069 -1;23120 -1;24055 -1;29584 -2;34289 -2;36107 -1;40268 -1;31593 -1;34522 -1;39698 -2;40760 -2;44520 -1;44719 -1;38684 -1;45014 -1;41769 -2;45565 -2;43038 -1;46335 -1;45688 -1;45958 -1;46511 -2;46783 -2;46974 -1;47112 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14069 B16128.86;23120 B16128.87;24055 B16128.88;29584 B16128.89;34289 B16128.90;29584 B16128.91;34289 B16128.92;36107 B16128.93;40268 B16128.94;31593 B16128.95;34522 B16128.96;39698 B16128.97;40760 B16128.98;39698 B16128.99;40760 B16128.100;44520 B16128.101;44719 B16128.102;38684 B16128.103;45014 B16128.104;41769 B16128.105;45565 B16128.106;41769 B16128.107;45565 B16128.108;43038 B16128.109;46335 B16128.110;45688 B16128.111;45958 B16128.112;46511 B16128.113;46783 B16128.114;46511 B16128.115;46783 B16128.116;46974 B16128.117;47112 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14064 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-725975) 33554432, degreeTerms% "14064 1;14068 -1;23375 -1;24055 -1;31854 -2;34289 -2;39857 -1;40268 -1;31933 -1;34522 -1;40101 -2;40760 -2;44637 -1;44719 -1;43988 -1;45014 -1;45371 -2;45565 -2;46273 -1;46335 -1;45813 -1;45958 -1;46662 -2;46783 -2;47050 -1;47112 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14068 B16128.86;23375 B16128.119;24055 B16128.88;31854 B16128.120;34289 B16128.90;31854 B16128.121;34289 B16128.92;39857 B16128.122;40268 B16128.94;31933 B16128.123;34522 B16128.96;40101 B16128.124;40760 B16128.98;40101 B16128.125;40760 B16128.100;44637 B16128.126;44719 B16128.102;43988 B16128.127;45014 B16128.104;45371 B16128.128;45565 B16128.106;45371 B16128.129;45565 B16128.108;46273 B16128.130;46335 B16128.110;45813 B16128.131;45958 B16128.112;46662 B16128.132;46783 B16128.114;46662 B16128.133;46783 B16128.116;47050 B16128.134;47112 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14064 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-57127) 4194304, degreeTerms% "14064 1;14067 -1;26957 -1;29584 -1;31854 -1;34289 -1;33924 -1;36107 -1;39857 -1;40268 -1;38749 -1;39698 -1;40101 -1;40760 -1;44231 -1;44520 -1;44637 -1;44719 -1;39687 -1;41769 -1;45371 -1;45565 -1;42445 -1;43038 -1;46273 -1;46335 -1;46453 -1;46511 -1;46662 -1;46783 -1;46886 -1;46974 -1;47050 -1;47112 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14067 B16128.135;26957 B16128.136;29584 B16128.89;31854 B16128.120;34289 B16128.90;33924 B16128.137;36107 B16128.93;39857 B16128.122;40268 B16128.94;38749 B16128.138;39698 B16128.97;40101 B16128.124;40760 B16128.98;44231 B16128.139;44520 B16128.101;44637 B16128.126;44719 B16128.102;39687 B16128.140;41769 B16128.105;45371 B16128.128;45565 B16128.106;42445 B16128.141;43038 B16128.109;46273 B16128.130;46335 B16128.110;46453 B16128.142;46511 B16128.113;46662 B16128.132;46783 B16128.114;46886 B16128.143;46974 B16128.117;47050 B16128.134;47112 B16128.118"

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

noncomputable def row13 : WeightedRow := ⟨mkRat (-57127) 4194304, degreeTerms% "14064 1;14067 -1;26957 -1;29584 -1;31854 -1;34289 -1;33924 -1;36107 -1;39857 -1;40268 -1;38749 -1;39698 -1;40101 -1;40760 -1;44231 -1;44520 -1;44637 -1;44719 -1;39687 -1;41769 -1;45371 -1;45565 -1;42445 -1;43038 -1;46273 -1;46335 -1;46453 -1;46511 -1;46662 -1;46783 -1;46886 -1;46974 -1;47050 -1;47112 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14064 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-109693) 8388608, degreeTerms% "14064 1;14066 -1;30779 -1;31593 -1;31933 -1;34522 -1;38749 -2;39698 -2;40101 -2;40760 -2;44231 -1;44520 -1;44637 -1;44719 -1;44345 -1;45688 -1;45813 -1;45958 -1;46453 -2;46511 -2;46662 -2;46783 -2;46886 -1;46974 -1;47050 -1;47112 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14066 B16128.86;30779 B16128.144;31593 B16128.95;31933 B16128.123;34522 B16128.96;38749 B16128.138;39698 B16128.97;40101 B16128.124;40760 B16128.98;38749 B16128.145;39698 B16128.99;40101 B16128.125;40760 B16128.100;44231 B16128.139;44520 B16128.101;44637 B16128.126;44719 B16128.102;44345 B16128.146;45688 B16128.111;45813 B16128.131;45958 B16128.112;46453 B16128.142;46511 B16128.113;46662 B16128.132;46783 B16128.114;46453 B16128.147;46511 B16128.115;46662 B16128.133;46783 B16128.116;46886 B16128.143;46974 B16128.117;47050 B16128.134;47112 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14064 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-575873) 33554432, degreeTerms% "14064 1;14065 -1;37907 -1;38684 -1;43988 -1;45014 -1;39687 -2;41769 -2;45371 -2;45565 -2;42445 -1;43038 -1;46273 -1;46335 -1;44345 -1;45688 -1;45813 -1;45958 -1;46453 -2;46511 -2;46662 -2;46783 -2;46886 -1;46974 -1;47050 -1;47112 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14065 B16128.86;37907 B16128.148;38684 B16128.103;43988 B16128.127;45014 B16128.104;39687 B16128.140;41769 B16128.105;45371 B16128.128;45565 B16128.106;39687 B16128.149;41769 B16128.107;45371 B16128.129;45565 B16128.108;42445 B16128.141;43038 B16128.109;46273 B16128.130;46335 B16128.110;44345 B16128.146;45688 B16128.111;45813 B16128.131;45958 B16128.112;46453 B16128.142;46511 B16128.113;46662 B16128.132;46783 B16128.114;46453 B16128.147;46511 B16128.115;46662 B16128.133;46783 B16128.116;46886 B16128.143;46974 B16128.117;47050 B16128.134;47112 B16128.118"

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

end EN.Certificate.ReplayDegreeRows.Rows16272
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16288

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14070 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-552133) 67108864, degreeTerms% "14070 1;14075 -1;23121 -1;24056 -1;29585 -2;34291 -2;36106 -1;40269 -1;31596 -1;34525 -1;39701 -2;40762 -2;44521 -1;44720 -1;38663 -1;45012 -1;41756 -2;45566 -2;43030 -1;46336 -1;45690 -1;45960 -1;46513 -2;46785 -2;46975 -1;47113 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14075 B16128.86;23121 B16128.87;24056 B16128.88;29585 B16128.89;34291 B16128.90;29585 B16128.91;34291 B16128.92;36106 B16128.93;40269 B16128.94;31596 B16128.95;34525 B16128.96;39701 B16128.97;40762 B16128.98;39701 B16128.99;40762 B16128.100;44521 B16128.101;44720 B16128.102;38663 B16128.103;45012 B16128.104;41756 B16128.105;45566 B16128.106;41756 B16128.107;45566 B16128.108;43030 B16128.109;46336 B16128.110;45690 B16128.111;45960 B16128.112;46513 B16128.113;46785 B16128.114;46513 B16128.115;46785 B16128.116;46975 B16128.117;47113 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14070 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-950245) 67108864, degreeTerms% "14070 1;14074 -1;23376 -1;24056 -1;31855 -2;34291 -2;39858 -1;40269 -1;31935 -1;34525 -1;40103 -2;40762 -2;44638 -1;44720 -1;43985 -1;45012 -1;45370 -2;45566 -2;46272 -1;46336 -1;45815 -1;45960 -1;46664 -2;46785 -2;47051 -1;47113 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14074 B16128.86;23376 B16128.119;24056 B16128.88;31855 B16128.120;34291 B16128.90;31855 B16128.121;34291 B16128.92;39858 B16128.122;40269 B16128.94;31935 B16128.123;34525 B16128.96;40103 B16128.124;40762 B16128.98;40103 B16128.125;40762 B16128.100;44638 B16128.126;44720 B16128.102;43985 B16128.127;45012 B16128.104;45370 B16128.128;45566 B16128.106;45370 B16128.129;45566 B16128.108;46272 B16128.130;46336 B16128.110;45815 B16128.131;45960 B16128.112;46664 B16128.132;46785 B16128.114;46664 B16128.133;46785 B16128.116;47051 B16128.134;47113 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14070 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1045297) 67108864, degreeTerms% "14070 1;14073 -1;26958 -1;29585 -1;31855 -1;34291 -1;33923 -1;36106 -1;39858 -1;40269 -1;38751 -1;39701 -1;40103 -1;40762 -1;44232 -1;44521 -1;44638 -1;44720 -1;39664 -1;41756 -1;45370 -1;45566 -1;42440 -1;43030 -1;46272 -1;46336 -1;46455 -1;46513 -1;46664 -1;46785 -1;46887 -1;46975 -1;47051 -1;47113 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14073 B16128.135;26958 B16128.136;29585 B16128.89;31855 B16128.120;34291 B16128.90;33923 B16128.137;36106 B16128.93;39858 B16128.122;40269 B16128.94;38751 B16128.138;39701 B16128.97;40103 B16128.124;40762 B16128.98;44232 B16128.139;44521 B16128.101;44638 B16128.126;44720 B16128.102;39664 B16128.140;41756 B16128.105;45370 B16128.128;45566 B16128.106;42440 B16128.141;43030 B16128.109;46272 B16128.130;46336 B16128.110;46455 B16128.142;46513 B16128.113;46664 B16128.132;46785 B16128.114;46887 B16128.143;46975 B16128.117;47051 B16128.134;47113 B16128.118"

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

noncomputable def row3 : WeightedRow := ⟨mkRat (-1045297) 67108864, degreeTerms% "14070 1;14073 -1;26958 -1;29585 -1;31855 -1;34291 -1;33923 -1;36106 -1;39858 -1;40269 -1;38751 -1;39701 -1;40103 -1;40762 -1;44232 -1;44521 -1;44638 -1;44720 -1;39664 -1;41756 -1;45370 -1;45566 -1;42440 -1;43030 -1;46272 -1;46336 -1;46455 -1;46513 -1;46664 -1;46785 -1;46887 -1;46975 -1;47051 -1;47113 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14070 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-7397) 524288, degreeTerms% "14070 1;14072 -1;30805 -1;31596 -1;31935 -1;34525 -1;38751 -2;39701 -2;40103 -2;40762 -2;44232 -1;44521 -1;44638 -1;44720 -1;44372 -1;45690 -1;45815 -1;45960 -1;46455 -2;46513 -2;46664 -2;46785 -2;46887 -1;46975 -1;47051 -1;47113 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14072 B16128.86;30805 B16128.144;31596 B16128.95;31935 B16128.123;34525 B16128.96;38751 B16128.138;39701 B16128.97;40103 B16128.124;40762 B16128.98;38751 B16128.145;39701 B16128.99;40103 B16128.125;40762 B16128.100;44232 B16128.139;44521 B16128.101;44638 B16128.126;44720 B16128.102;44372 B16128.146;45690 B16128.111;45815 B16128.131;45960 B16128.112;46455 B16128.142;46513 B16128.113;46664 B16128.132;46785 B16128.114;46455 B16128.147;46513 B16128.115;46664 B16128.133;46785 B16128.116;46887 B16128.143;46975 B16128.117;47051 B16128.134;47113 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14070 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1218581) 67108864, degreeTerms% "14070 1;14071 -1;37877 -1;38663 -1;43985 -1;45012 -1;39664 -2;41756 -2;45370 -2;45566 -2;42440 -1;43030 -1;46272 -1;46336 -1;44372 -1;45690 -1;45815 -1;45960 -1;46455 -2;46513 -2;46664 -2;46785 -2;46887 -1;46975 -1;47051 -1;47113 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14071 B16128.86;37877 B16128.148;38663 B16128.103;43985 B16128.127;45012 B16128.104;39664 B16128.140;41756 B16128.105;45370 B16128.128;45566 B16128.106;39664 B16128.149;41756 B16128.107;45370 B16128.129;45566 B16128.108;42440 B16128.141;43030 B16128.109;46272 B16128.130;46336 B16128.110;44372 B16128.146;45690 B16128.111;45815 B16128.131;45960 B16128.112;46455 B16128.142;46513 B16128.113;46664 B16128.132;46785 B16128.114;46455 B16128.147;46513 B16128.115;46664 B16128.133;46785 B16128.116;46887 B16128.143;46975 B16128.117;47051 B16128.134;47113 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14076 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-353015) 16777216, degreeTerms% "14076 1;14082 -1;23123 -1;24057 -1;29587 -1;34292 -1;29591 -1;34293 -1;36109 -1;40270 -1;31597 -1;34526 -1;39702 -1;40763 -1;39703 -1;40764 -1;44522 -1;44721 -1;38689 -1;45016 -1;41771 -1;45568 -1;41774 -1;45569 -1;43040 -1;46338 -1;45691 -1;45962 -1;46514 -1;46787 -1;46515 -1;46788 -1;46979 -1;47118 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14082 B16128.86;23123 B16128.87;24057 B16128.88;29587 B16128.89;34292 B16128.90;29591 B16128.91;34293 B16128.92;36109 B16128.93;40270 B16128.94;31597 B16128.95;34526 B16128.96;39702 B16128.97;40763 B16128.98;39703 B16128.99;40764 B16128.100;44522 B16128.101;44721 B16128.102;38689 B16128.103;45016 B16128.104;41771 B16128.105;45568 B16128.106;41774 B16128.107;45569 B16128.108;43040 B16128.109;46338 B16128.110;45691 B16128.111;45962 B16128.112;46514 B16128.113;46787 B16128.114;46515 B16128.115;46788 B16128.116;46979 B16128.117;47118 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14076 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-141237) 8388608, degreeTerms% "14076 1;14081 -1;23371 -1;24057 -1;31848 -1;34292 -1;31849 -1;34293 -1;39856 -1;40270 -1;31930 -1;34526 -1;40096 -1;40763 -1;40097 -1;40764 -1;44636 -1;44721 -1;43983 -1;45016 -1;45372 -1;45568 -1;45375 -1;45569 -1;46275 -1;46338 -1;45817 -1;45962 -1;46666 -1;46787 -1;46667 -1;46788 -1;47056 -1;47118 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14081 B16128.86;23371 B16128.119;24057 B16128.88;31848 B16128.120;34292 B16128.90;31849 B16128.121;34293 B16128.92;39856 B16128.152;40270 B16128.94;31930 B16128.123;34526 B16128.96;40096 B16128.124;40763 B16128.98;40097 B16128.125;40764 B16128.100;44636 B16128.153;44721 B16128.102;43983 B16128.127;45016 B16128.104;45372 B16128.128;45568 B16128.106;45375 B16128.129;45569 B16128.108;46275 B16128.130;46338 B16128.110;45817 B16128.131;45962 B16128.112;46666 B16128.132;46787 B16128.114;46667 B16128.133;46788 B16128.116;47056 B16128.134;47118 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14076 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1342567) 67108864, degreeTerms% "14076 1;14080 -1;26921 -1;29587 -1;31848 -1;34292 -1;33904 -1;36109 -1;39856 -1;40270 -1;38752 -1;39702 -1;40096 -1;40763 -1;44233 -1;44522 -1;44636 -1;44721 -1;39637 -1;41771 -1;45372 -1;45568 -1;42419 -1;43040 -1;46275 -1;46338 -1;46456 -1;46514 -1;46666 -1;46787 -1;46891 -1;46979 -1;47056 -1;47118 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14080 B16128.86;26921 B16128.136;29587 B16128.89;31848 B16128.120;34292 B16128.90;33904 B16128.137;36109 B16128.93;39856 B16128.152;40270 B16128.94;38752 B16128.138;39702 B16128.97;40096 B16128.124;40763 B16128.98;44233 B16128.139;44522 B16128.101;44636 B16128.153;44721 B16128.102;39637 B16128.140;41771 B16128.105;45372 B16128.128;45568 B16128.106;42419 B16128.141;43040 B16128.109;46275 B16128.130;46338 B16128.110;46456 B16128.142;46514 B16128.113;46666 B16128.132;46787 B16128.114;46891 B16128.143;46979 B16128.117;47056 B16128.134;47118 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14076 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-588759) 33554432, degreeTerms% "14076 1;14079 -1;26959 -1;29591 -1;31849 -1;34293 -1;33904 -1;36109 -1;39856 -1;40270 -1;38753 -1;39703 -1;40097 -1;40764 -1;44233 -1;44522 -1;44636 -1;44721 -1;39688 -1;41774 -1;45375 -1;45569 -1;42419 -1;43040 -1;46275 -1;46338 -1;46457 -1;46515 -1;46667 -1;46788 -1;46891 -1;46979 -1;47056 -1;47118 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14079 B16128.86;26959 B16128.151;29591 B16128.91;31849 B16128.121;34293 B16128.92;33904 B16128.137;36109 B16128.93;39856 B16128.152;40270 B16128.94;38753 B16128.145;39703 B16128.99;40097 B16128.125;40764 B16128.100;44233 B16128.139;44522 B16128.101;44636 B16128.153;44721 B16128.102;39688 B16128.149;41774 B16128.107;45375 B16128.129;45569 B16128.108;42419 B16128.141;43040 B16128.109;46275 B16128.130;46338 B16128.110;46457 B16128.147;46515 B16128.115;46667 B16128.133;46788 B16128.116;46891 B16128.143;46979 B16128.117;47056 B16128.134;47118 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14076 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-625305) 33554432, degreeTerms% "14076 1;14078 -1;30806 -1;31597 -1;31930 -1;34526 -1;38752 -1;39702 -1;40096 -1;40763 -1;38753 -1;39703 -1;40097 -1;40764 -1;44233 -1;44522 -1;44636 -1;44721 -1;44389 -1;45691 -1;45817 -1;45962 -1;46456 -1;46514 -1;46666 -1;46787 -1;46457 -1;46515 -1;46667 -1;46788 -1;46891 -1;46979 -1;47056 -1;47118 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14078 B16128.86;30806 B16128.144;31597 B16128.95;31930 B16128.123;34526 B16128.96;38752 B16128.138;39702 B16128.97;40096 B16128.124;40763 B16128.98;38753 B16128.145;39703 B16128.99;40097 B16128.125;40764 B16128.100;44233 B16128.139;44522 B16128.101;44636 B16128.153;44721 B16128.102;44389 B16128.146;45691 B16128.111;45817 B16128.131;45962 B16128.112;46456 B16128.142;46514 B16128.113;46666 B16128.132;46787 B16128.114;46457 B16128.147;46515 B16128.115;46667 B16128.133;46788 B16128.116;46891 B16128.143;46979 B16128.117;47056 B16128.134;47118 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14076 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1110367) 67108864, degreeTerms% "14076 1;14077 -1;37909 -1;38689 -1;43983 -1;45016 -1;39637 -1;41771 -1;45372 -1;45568 -1;39688 -1;41774 -1;45375 -1;45569 -1;42419 -1;43040 -1;46275 -1;46338 -1;44389 -1;45691 -1;45817 -1;45962 -1;46456 -1;46514 -1;46666 -1;46787 -1;46457 -1;46515 -1;46667 -1;46788 -1;46891 -1;46979 -1;47056 -1;47118 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14077 B16128.86;37909 B16128.148;38689 B16128.103;43983 B16128.127;45016 B16128.104;39637 B16128.140;41771 B16128.105;45372 B16128.128;45568 B16128.106;39688 B16128.149;41774 B16128.107;45375 B16128.129;45569 B16128.108;42419 B16128.141;43040 B16128.109;46275 B16128.130;46338 B16128.110;44389 B16128.146;45691 B16128.111;45817 B16128.131;45962 B16128.112;46456 B16128.142;46514 B16128.113;46666 B16128.132;46787 B16128.114;46457 B16128.147;46515 B16128.115;46667 B16128.133;46788 B16128.116;46891 B16128.143;46979 B16128.117;47056 B16128.134;47118 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14083 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-9085) 1048576, degreeTerms% "14083 1;14088 -1;23124 -1;24058 -1;29592 -2;34295 -2;36111 -1;40272 -1;31598 -1;34528 -1;39704 -2;40765 -2;44523 -1;44722 -1;38686 -1;45015 -1;41776 -2;45570 -2;43043 -1;46339 -1;45692 -1;45963 -1;46516 -2;46789 -2;46980 -1;47119 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14088 B16128.86;23124 B16128.87;24058 B16128.88;29592 B16128.89;34295 B16128.90;29592 B16128.91;34295 B16128.92;36111 B16128.93;40272 B16128.94;31598 B16128.95;34528 B16128.96;39704 B16128.97;40765 B16128.98;39704 B16128.99;40765 B16128.100;44523 B16128.101;44722 B16128.102;38686 B16128.103;45015 B16128.104;41776 B16128.105;45570 B16128.106;41776 B16128.107;45570 B16128.108;43043 B16128.109;46339 B16128.110;45692 B16128.111;45963 B16128.112;46516 B16128.113;46789 B16128.114;46516 B16128.115;46789 B16128.116;46980 B16128.117;47119 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14083 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1213217) 67108864, degreeTerms% "14083 1;14087 -1;23372 -1;24058 -1;31851 -2;34295 -2;39858 -1;40272 -1;31932 -1;34528 -1;40099 -2;40765 -2;44638 -1;44722 -1;43973 -1;45015 -1;45378 -2;45570 -2;46279 -1;46339 -1;45818 -1;45963 -1;46668 -2;46789 -2;47057 -1;47119 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14087 B16128.86;23372 B16128.119;24058 B16128.88;31851 B16128.120;34295 B16128.90;31851 B16128.121;34295 B16128.92;39858 B16128.152;40272 B16128.94;31932 B16128.123;34528 B16128.96;40099 B16128.124;40765 B16128.98;40099 B16128.125;40765 B16128.100;44638 B16128.153;44722 B16128.102;43973 B16128.127;45015 B16128.104;45378 B16128.128;45570 B16128.106;45378 B16128.129;45570 B16128.108;46279 B16128.130;46339 B16128.110;45818 B16128.131;45963 B16128.112;46668 B16128.132;46789 B16128.114;46668 B16128.133;46789 B16128.116;47057 B16128.134;47119 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14083 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-571475) 67108864, degreeTerms% "14083 1;14086 -1;26960 -1;29592 -1;31851 -1;34295 -1;33925 -1;36111 -1;39858 -1;40272 -1;38754 -1;39704 -1;40099 -1;40765 -1;44234 -1;44523 -1;44638 -1;44722 -1;39671 -1;41776 -1;45378 -1;45570 -1;42446 -1;43043 -1;46279 -1;46339 -1;46458 -1;46516 -1;46668 -1;46789 -1;46892 -1;46980 -1;47057 -1;47119 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14086 B16128.135;26960 B16128.136;29592 B16128.89;31851 B16128.120;34295 B16128.90;33925 B16128.137;36111 B16128.93;39858 B16128.152;40272 B16128.94;38754 B16128.138;39704 B16128.97;40099 B16128.124;40765 B16128.98;44234 B16128.139;44523 B16128.101;44638 B16128.153;44722 B16128.102;39671 B16128.140;41776 B16128.105;45378 B16128.128;45570 B16128.106;42446 B16128.141;43043 B16128.109;46279 B16128.130;46339 B16128.110;46458 B16128.142;46516 B16128.113;46668 B16128.132;46789 B16128.114;46892 B16128.143;46980 B16128.117;47057 B16128.134;47119 B16128.118"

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

noncomputable def row15 : WeightedRow := ⟨mkRat (-571475) 67108864, degreeTerms% "14083 1;14086 -1;26960 -1;29592 -1;31851 -1;34295 -1;33925 -1;36111 -1;39858 -1;40272 -1;38754 -1;39704 -1;40099 -1;40765 -1;44234 -1;44523 -1;44638 -1;44722 -1;39671 -1;41776 -1;45378 -1;45570 -1;42446 -1;43043 -1;46279 -1;46339 -1;46458 -1;46516 -1;46668 -1;46789 -1;46892 -1;46980 -1;47057 -1;47119 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows16288
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16304

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14083 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-857679) 67108864, degreeTerms% "14083 1;14085 -1;30807 -1;31598 -1;31932 -1;34528 -1;38754 -2;39704 -2;40099 -2;40765 -2;44234 -1;44523 -1;44638 -1;44722 -1;44378 -1;45692 -1;45818 -1;45963 -1;46458 -2;46516 -2;46668 -2;46789 -2;46892 -1;46980 -1;47057 -1;47119 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14085 B16128.86;30807 B16128.144;31598 B16128.95;31932 B16128.123;34528 B16128.96;38754 B16128.138;39704 B16128.97;40099 B16128.124;40765 B16128.98;38754 B16128.145;39704 B16128.99;40099 B16128.125;40765 B16128.100;44234 B16128.139;44523 B16128.101;44638 B16128.153;44722 B16128.102;44378 B16128.146;45692 B16128.111;45818 B16128.131;45963 B16128.112;46458 B16128.142;46516 B16128.113;46668 B16128.132;46789 B16128.114;46458 B16128.147;46516 B16128.115;46668 B16128.133;46789 B16128.116;46892 B16128.143;46980 B16128.117;47057 B16128.134;47119 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14083 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-196107) 16777216, degreeTerms% "14083 1;14084 -1;37885 -1;38686 -1;43973 -1;45015 -1;39671 -2;41776 -2;45378 -2;45570 -2;42446 -1;43043 -1;46279 -1;46339 -1;44378 -1;45692 -1;45818 -1;45963 -1;46458 -2;46516 -2;46668 -2;46789 -2;46892 -1;46980 -1;47057 -1;47119 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14084 B16128.86;37885 B16128.148;38686 B16128.103;43973 B16128.127;45015 B16128.104;39671 B16128.140;41776 B16128.105;45378 B16128.128;45570 B16128.106;39671 B16128.149;41776 B16128.107;45378 B16128.129;45570 B16128.108;42446 B16128.141;43043 B16128.109;46279 B16128.130;46339 B16128.110;44378 B16128.146;45692 B16128.111;45818 B16128.131;45963 B16128.112;46458 B16128.142;46516 B16128.113;46668 B16128.132;46789 B16128.114;46458 B16128.147;46516 B16128.115;46668 B16128.133;46789 B16128.116;46892 B16128.143;46980 B16128.117;47057 B16128.134;47119 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14089 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-543663) 33554432, degreeTerms% "14089 1;14094 -1;23125 -1;24059 -1;29588 -2;34296 -2;36108 -1;40273 -1;31601 -1;34531 -1;39706 -2;40767 -2;44524 -1;44723 -1;38688 -1;45018 -1;41770 -2;45573 -2;43039 -1;46342 -1;45696 -1;45967 -1;46521 -2;46794 -2;46981 -1;47120 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14094 B16128.86;23125 B16128.87;24059 B16128.88;29588 B16128.89;34296 B16128.90;29588 B16128.91;34296 B16128.92;36108 B16128.93;40273 B16128.94;31601 B16128.95;34531 B16128.96;39706 B16128.97;40767 B16128.98;39706 B16128.99;40767 B16128.100;44524 B16128.101;44723 B16128.102;38688 B16128.103;45018 B16128.104;41770 B16128.105;45573 B16128.106;41770 B16128.107;45573 B16128.108;43039 B16128.109;46342 B16128.110;45696 B16128.111;45967 B16128.112;46521 B16128.113;46794 B16128.114;46521 B16128.115;46794 B16128.116;46981 B16128.117;47120 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14089 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-581033) 33554432, degreeTerms% "14089 1;14093 -1;23377 -1;24059 -1;31856 -2;34296 -2;39859 -1;40273 -1;31938 -1;34531 -1;40105 -2;40767 -2;44639 -1;44723 -1;43989 -1;45018 -1;45361 -2;45573 -2;46274 -1;46342 -1;45822 -1;45967 -1;46673 -2;46794 -2;47058 -1;47120 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14093 B16128.86;23377 B16128.119;24059 B16128.88;31856 B16128.120;34296 B16128.90;31856 B16128.121;34296 B16128.92;39859 B16128.122;40273 B16128.94;31938 B16128.123;34531 B16128.96;40105 B16128.124;40767 B16128.98;40105 B16128.125;40767 B16128.100;44639 B16128.126;44723 B16128.102;43989 B16128.127;45018 B16128.104;45361 B16128.154;45573 B16128.106;45361 B16128.155;45573 B16128.108;46274 B16128.130;46342 B16128.110;45822 B16128.131;45967 B16128.112;46673 B16128.132;46794 B16128.114;46673 B16128.133;46794 B16128.116;47058 B16128.134;47120 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14089 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-764949) 67108864, degreeTerms% "14089 1;14092 -1;26931 -1;29588 -1;31856 -1;34296 -1;33882 -1;36108 -1;39859 -1;40273 -1;38756 -1;39706 -1;40105 -1;40767 -1;44235 -1;44524 -1;44639 -1;44723 -1;39626 -1;41770 -1;45361 -1;45573 -1;42395 -1;43039 -1;46274 -1;46342 -1;46463 -1;46521 -1;46673 -1;46794 -1;46893 -1;46981 -1;47058 -1;47120 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14092 B16128.135;26931 B16128.136;29588 B16128.89;31856 B16128.120;34296 B16128.90;33882 B16128.137;36108 B16128.93;39859 B16128.122;40273 B16128.94;38756 B16128.138;39706 B16128.97;40105 B16128.124;40767 B16128.98;44235 B16128.139;44524 B16128.101;44639 B16128.126;44723 B16128.102;39626 B16128.140;41770 B16128.105;45361 B16128.154;45573 B16128.106;42395 B16128.141;43039 B16128.109;46274 B16128.130;46342 B16128.110;46463 B16128.142;46521 B16128.113;46673 B16128.132;46794 B16128.114;46893 B16128.143;46981 B16128.117;47058 B16128.134;47120 B16128.118"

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

noncomputable def row5 : WeightedRow := ⟨mkRat (-764949) 67108864, degreeTerms% "14089 1;14092 -1;26931 -1;29588 -1;31856 -1;34296 -1;33882 -1;36108 -1;39859 -1;40273 -1;38756 -1;39706 -1;40105 -1;40767 -1;44235 -1;44524 -1;44639 -1;44723 -1;39626 -1;41770 -1;45361 -1;45573 -1;42395 -1;43039 -1;46274 -1;46342 -1;46463 -1;46521 -1;46673 -1;46794 -1;46893 -1;46981 -1;47058 -1;47120 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14089 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-513109) 33554432, degreeTerms% "14089 1;14091 -1;30808 -1;31601 -1;31938 -1;34531 -1;38756 -2;39706 -2;40105 -2;40767 -2;44235 -1;44524 -1;44639 -1;44723 -1;44390 -1;45696 -1;45822 -1;45967 -1;46463 -2;46521 -2;46673 -2;46794 -2;46893 -1;46981 -1;47058 -1;47120 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14091 B16128.86;30808 B16128.144;31601 B16128.95;31938 B16128.123;34531 B16128.96;38756 B16128.138;39706 B16128.97;40105 B16128.124;40767 B16128.98;38756 B16128.145;39706 B16128.99;40105 B16128.125;40767 B16128.100;44235 B16128.139;44524 B16128.101;44639 B16128.126;44723 B16128.102;44390 B16128.146;45696 B16128.111;45822 B16128.131;45967 B16128.112;46463 B16128.142;46521 B16128.113;46673 B16128.132;46794 B16128.114;46463 B16128.147;46521 B16128.115;46673 B16128.133;46794 B16128.116;46893 B16128.143;46981 B16128.117;47058 B16128.134;47120 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14089 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1130793) 67108864, degreeTerms% "14089 1;14090 -1;37908 -1;38688 -1;43989 -1;45018 -1;39626 -2;41770 -2;45361 -2;45573 -2;42395 -1;43039 -1;46274 -1;46342 -1;44390 -1;45696 -1;45822 -1;45967 -1;46463 -2;46521 -2;46673 -2;46794 -2;46893 -1;46981 -1;47058 -1;47120 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14090 B16128.86;37908 B16128.148;38688 B16128.103;43989 B16128.127;45018 B16128.104;39626 B16128.140;41770 B16128.105;45361 B16128.154;45573 B16128.106;39626 B16128.149;41770 B16128.107;45361 B16128.155;45573 B16128.108;42395 B16128.141;43039 B16128.109;46274 B16128.130;46342 B16128.110;44390 B16128.146;45696 B16128.111;45822 B16128.131;45967 B16128.112;46463 B16128.142;46521 B16128.113;46673 B16128.132;46794 B16128.114;46463 B16128.147;46521 B16128.115;46673 B16128.133;46794 B16128.116;46893 B16128.143;46981 B16128.117;47058 B16128.134;47120 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14095 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-607029) 33554432, degreeTerms% "14095 1;14101 -1;23126 -1;24060 -1;29589 -1;34297 -1;29593 -1;34299 -1;36110 -1;40275 -1;31599 -1;34529 -1;39705 -1;40766 -1;39708 -1;40768 -1;44525 -1;44724 -1;38690 -1;45019 -1;41773 -1;45574 -1;41775 -1;45575 -1;43042 -1;46343 -1;45695 -1;45966 -1;46520 -1;46793 -1;46522 -1;46795 -1;46982 -1;47121 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14101 B16128.86;23126 B16128.87;24060 B16128.88;29589 B16128.89;34297 B16128.90;29593 B16128.91;34299 B16128.92;36110 B16128.93;40275 B16128.94;31599 B16128.95;34529 B16128.96;39705 B16128.97;40766 B16128.98;39708 B16128.99;40768 B16128.100;44525 B16128.101;44724 B16128.102;38690 B16128.103;45019 B16128.104;41773 B16128.105;45574 B16128.106;41775 B16128.107;45575 B16128.108;43042 B16128.109;46343 B16128.110;45695 B16128.111;45966 B16128.112;46520 B16128.113;46793 B16128.114;46522 B16128.115;46795 B16128.116;46982 B16128.117;47121 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14095 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1321339) 67108864, degreeTerms% "14095 1;14100 -1;23378 -1;24060 -1;31857 -1;34297 -1;31859 -1;34299 -1;39860 -1;40275 -1;31936 -1;34529 -1;40104 -1;40766 -1;40107 -1;40768 -1;44640 -1;44724 -1;43990 -1;45019 -1;45374 -1;45574 -1;45376 -1;45575 -1;46277 -1;46343 -1;45821 -1;45966 -1;46672 -1;46793 -1;46674 -1;46795 -1;47059 -1;47121 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14100 B16128.86;23378 B16128.119;24060 B16128.88;31857 B16128.120;34297 B16128.90;31859 B16128.121;34299 B16128.92;39860 B16128.152;40275 B16128.94;31936 B16128.123;34529 B16128.96;40104 B16128.124;40766 B16128.98;40107 B16128.125;40768 B16128.100;44640 B16128.153;44724 B16128.102;43990 B16128.127;45019 B16128.104;45374 B16128.128;45574 B16128.106;45376 B16128.129;45575 B16128.108;46277 B16128.130;46343 B16128.110;45821 B16128.131;45966 B16128.112;46672 B16128.132;46793 B16128.114;46674 B16128.133;46795 B16128.116;47059 B16128.134;47121 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14095 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-739629) 67108864, degreeTerms% "14095 1;14099 -1;26940 -1;29589 -1;31857 -1;34297 -1;33912 -1;36110 -1;39860 -1;40275 -1;38755 -1;39705 -1;40104 -1;40766 -1;44236 -1;44525 -1;44640 -1;44724 -1;39647 -1;41773 -1;45374 -1;45574 -1;42435 -1;43042 -1;46277 -1;46343 -1;46462 -1;46520 -1;46672 -1;46793 -1;46894 -1;46982 -1;47059 -1;47121 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14099 B16128.86;26940 B16128.136;29589 B16128.89;31857 B16128.120;34297 B16128.90;33912 B16128.137;36110 B16128.93;39860 B16128.152;40275 B16128.94;38755 B16128.138;39705 B16128.97;40104 B16128.124;40766 B16128.98;44236 B16128.139;44525 B16128.101;44640 B16128.153;44724 B16128.102;39647 B16128.140;41773 B16128.105;45374 B16128.128;45574 B16128.106;42435 B16128.141;43042 B16128.109;46277 B16128.130;46343 B16128.110;46462 B16128.142;46520 B16128.113;46672 B16128.132;46793 B16128.114;46894 B16128.143;46982 B16128.117;47059 B16128.134;47121 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14095 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-953997) 67108864, degreeTerms% "14095 1;14098 -1;26961 -1;29593 -1;31859 -1;34299 -1;33912 -1;36110 -1;39860 -1;40275 -1;38758 -1;39708 -1;40107 -1;40768 -1;44236 -1;44525 -1;44640 -1;44724 -1;39689 -1;41775 -1;45376 -1;45575 -1;42435 -1;43042 -1;46277 -1;46343 -1;46464 -1;46522 -1;46674 -1;46795 -1;46894 -1;46982 -1;47059 -1;47121 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14098 B16128.86;26961 B16128.151;29593 B16128.91;31859 B16128.121;34299 B16128.92;33912 B16128.137;36110 B16128.93;39860 B16128.152;40275 B16128.94;38758 B16128.145;39708 B16128.99;40107 B16128.125;40768 B16128.100;44236 B16128.139;44525 B16128.101;44640 B16128.153;44724 B16128.102;39689 B16128.149;41775 B16128.107;45376 B16128.129;45575 B16128.108;42435 B16128.141;43042 B16128.109;46277 B16128.130;46343 B16128.110;46464 B16128.147;46522 B16128.115;46674 B16128.133;46795 B16128.116;46894 B16128.143;46982 B16128.117;47059 B16128.134;47121 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14095 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1025543) 67108864, degreeTerms% "14095 1;14097 -1;30788 -1;31599 -1;31936 -1;34529 -1;38755 -1;39705 -1;40104 -1;40766 -1;38758 -1;39708 -1;40107 -1;40768 -1;44236 -1;44525 -1;44640 -1;44724 -1;44355 -1;45695 -1;45821 -1;45966 -1;46462 -1;46520 -1;46672 -1;46793 -1;46464 -1;46522 -1;46674 -1;46795 -1;46894 -1;46982 -1;47059 -1;47121 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14097 B16128.86;30788 B16128.144;31599 B16128.95;31936 B16128.123;34529 B16128.96;38755 B16128.138;39705 B16128.97;40104 B16128.124;40766 B16128.98;38758 B16128.145;39708 B16128.99;40107 B16128.125;40768 B16128.100;44236 B16128.139;44525 B16128.101;44640 B16128.153;44724 B16128.102;44355 B16128.146;45695 B16128.111;45821 B16128.131;45966 B16128.112;46462 B16128.142;46520 B16128.113;46672 B16128.132;46793 B16128.114;46464 B16128.147;46522 B16128.115;46674 B16128.133;46795 B16128.116;46894 B16128.143;46982 B16128.117;47059 B16128.134;47121 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14095 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-208671) 16777216, degreeTerms% "14095 1;14096 -1;37910 -1;38690 -1;43990 -1;45019 -1;39647 -1;41773 -1;45374 -1;45574 -1;39689 -1;41775 -1;45376 -1;45575 -1;42435 -1;43042 -1;46277 -1;46343 -1;44355 -1;45695 -1;45821 -1;45966 -1;46462 -1;46520 -1;46672 -1;46793 -1;46464 -1;46522 -1;46674 -1;46795 -1;46894 -1;46982 -1;47059 -1;47121 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14096 B16128.86;37910 B16128.148;38690 B16128.103;43990 B16128.127;45019 B16128.104;39647 B16128.140;41773 B16128.105;45374 B16128.128;45574 B16128.106;39689 B16128.149;41775 B16128.107;45376 B16128.129;45575 B16128.108;42435 B16128.141;43042 B16128.109;46277 B16128.130;46343 B16128.110;44355 B16128.146;45695 B16128.111;45821 B16128.131;45966 B16128.112;46462 B16128.142;46520 B16128.113;46672 B16128.132;46793 B16128.114;46464 B16128.147;46522 B16128.115;46674 B16128.133;46795 B16128.116;46894 B16128.143;46982 B16128.117;47059 B16128.134;47121 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14102 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-419409) 16777216, degreeTerms% "14102 1;14108 -1;23127 -1;24061 -1;29569 -1;34300 -1;29594 -1;34313 -1;36094 -1;40276 -1;31602 -1;34542 -1;39710 -1;40769 -1;39735 -1;40788 -1;44527 -1;44725 -1;38671 -1;45030 -1;41728 -1;45561 -1;41742 -1;45576 -1;43018 -1;46332 -1;45706 -1;45989 -1;46523 -1;46796 -1;46531 -1;46805 -1;46983 -1;47122 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14108 B16128.86;23127 B16128.87;24061 B16128.88;29569 B16128.89;34300 B16128.90;29594 B16128.91;34313 B16128.92;36094 B16128.93;40276 B16128.94;31602 B16128.95;34542 B16128.96;39710 B16128.97;40769 B16128.98;39735 B16128.99;40788 B16128.100;44527 B16128.101;44725 B16128.102;38671 B16128.103;45030 B16128.104;41728 B16128.105;45561 B16128.156;41742 B16128.107;45576 B16128.157;43018 B16128.109;46332 B16128.150;45706 B16128.111;45989 B16128.112;46523 B16128.113;46796 B16128.114;46531 B16128.158;46805 B16128.159;46983 B16128.117;47122 B16128.118"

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
  DegreeReuse.fromVerified 4 ⟨6015, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14102 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1263291) 67108864, degreeTerms% "14102 1;14107 -1;23403 -1;24061 -1;31877 -1;34300 -1;31882 -1;34313 -1;39861 -1;40276 -1;31972 -1;34542 -1;40155 -1;40769 -1;40172 -1;40788 -1;44642 -1;44725 -1;44020 -1;45030 -1;45347 -1;45561 -1;45356 -1;45576 -1;46256 -1;46332 -1;45833 -1;45989 -1;46675 -1;46796 -1;46702 -1;46805 -1;47060 -1;47122 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14107 B16128.86;23403 B16128.119;24061 B16128.88;31877 B16128.120;34300 B16128.90;31882 B16128.121;34313 B16128.92;39861 B16128.122;40276 B16128.94;31972 B16128.123;34542 B16128.96;40155 B16128.124;40769 B16128.98;40172 B16128.125;40788 B16128.100;44642 B16128.126;44725 B16128.102;44020 B16128.127;45030 B16128.104;45347 B16128.128;45561 B16128.156;45356 B16128.129;45576 B16128.157;46256 B16128.130;46332 B16128.150;45833 B16128.131;45989 B16128.112;46675 B16128.132;46796 B16128.114;46702 B16128.133;46805 B16128.159;47060 B16128.134;47122 B16128.118"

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

end EN.Certificate.ReplayDegreeRows.Rows16304
end
