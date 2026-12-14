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
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows17856
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P028
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P057
public import ENReplay.Keys.P060
public import ENReplay.Keys.P062
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import ENReplay.Keys.P069
public import ENReplay.Keys.P070
public import ENReplay.Keys.P072
public import ENReplay.Keys.P074
public import ENReplay.Keys.P075
public import ENReplay.Keys.P076
public import ENReplay.Keys.P077

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows17856

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15614 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2032389) 67108864, degreeTerms% "15614 1;15618 -1;31236 -1;34559 -1;34614 -1;36742 -1;40169 -1;42725 -1;42799 -1;43465 -1;40195 -1;42728 -1;42806 -1;43466 -1;46319 -1;47010 -1;47070 -1;47212 -1;44446 -1;45977 -1;46118 -1;47280 -1;46696 -1;47453 -1;47518 -1;47679 -1;46764 -1;47461 -1;47536 -1;47682 -1;47634 -1;47755 -1;47792 -1;47831 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15618 B17856.0;31236 B17856.1;34559 B17856.2;34614 B17856.3;36742 B17856.4;40169 B17856.5;42725 B17856.6;42799 B17856.7;43465 B17856.8;40195 B17856.9;42728 B17856.10;42806 B17856.11;43466 B17856.12;46319 B17856.13;47010 B17856.14;47070 B17856.15;47212 B17856.16;44446 B17856.17;45977 B17856.18;46118 B17856.19;47280 B17856.20;46696 B17856.21;47453 B17856.22;47518 B17856.23;47679 B17856.24;46764 B17856.25;47461 B17856.26;47536 B17856.27;47682 B17856.28;47634 B17856.29;47755 B17856.30;47792 B17856.31;47831 B17856.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15614 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-806335) 33554432, degreeTerms% "15614 1;15617 -1;36925 -1;37784 -1;40106 -1;42721 -1;40169 -1;42725 -1;42799 -1;43465 -1;40606 -1;43033 -1;46269 -1;47007 -1;46319 -1;47010 -1;47070 -1;47212 -1;40715 -1;43209 -1;46669 -1;47452 -1;46696 -1;47453 -1;47518 -1;47679 -1;43411 -1;43582 -1;47623 -1;47754 -1;47634 -1;47755 -1;47792 -1;47831 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15617 B17856.0;36925 B17856.33;37784 B17856.34;40106 B17856.35;42721 B17856.36;40169 B17856.5;42725 B17856.6;42799 B17856.7;43465 B17856.8;40606 B17856.37;43033 B17856.38;46269 B17856.39;47007 B17856.40;46319 B17856.13;47010 B17856.14;47070 B17856.15;47212 B17856.16;40715 B17856.41;43209 B17856.42;46669 B17856.43;47452 B17856.44;46696 B17856.21;47453 B17856.22;47518 B17856.23;47679 B17856.24;43411 B17856.45;43582 B17856.46;47623 B17856.47;47754 B17856.48;47634 B17856.29;47755 B17856.30;47792 B17856.31;47831 B17856.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15614 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-791417) 33554432, degreeTerms% "15614 1;15616 -1;36956 -1;37787 -1;40131 -1;42722 -1;40195 -1;42728 -1;42806 -1;43466 -1;40606 -1;43033 -1;46269 -1;47007 -1;46319 -1;47010 -1;47070 -1;47212 -1;40736 -1;43213 -1;46746 -1;47457 -1;46764 -1;47461 -1;47536 -1;47682 -1;43411 -1;43582 -1;47623 -1;47754 -1;47634 -1;47755 -1;47792 -1;47831 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15616 B17856.0;36956 B17856.49;37787 B17856.50;40131 B17856.51;42722 B17856.52;40195 B17856.9;42728 B17856.10;42806 B17856.11;43466 B17856.12;40606 B17856.37;43033 B17856.38;46269 B17856.39;47007 B17856.40;46319 B17856.13;47010 B17856.14;47070 B17856.15;47212 B17856.16;40736 B17856.53;43213 B17856.54;46746 B17856.55;47457 B17856.56;46764 B17856.25;47461 B17856.26;47536 B17856.27;47682 B17856.28;43411 B17856.45;43582 B17856.46;47623 B17856.47;47754 B17856.48;47634 B17856.29;47755 B17856.30;47792 B17856.31;47831 B17856.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15614 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-873621) 33554432, degreeTerms% "15614 1;15615 -1;38033 -1;40511 -1;44424 -1;45973 -1;44446 -1;45977 -1;46118 -1;47280 -1;40715 -1;43209 -1;46669 -1;47452 -1;46696 -1;47453 -1;47518 -1;47679 -1;40736 -1;43213 -1;46746 -1;47457 -1;46764 -1;47461 -1;47536 -1;47682 -1;43411 -1;43582 -1;47623 -1;47754 -1;47634 -1;47755 -1;47792 -1;47831 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15615 B17856.0;38033 B17856.57;40511 B17856.58;44424 B17856.59;45973 B17856.60;44446 B17856.17;45977 B17856.18;46118 B17856.19;47280 B17856.20;40715 B17856.41;43209 B17856.42;46669 B17856.43;47452 B17856.44;46696 B17856.21;47453 B17856.22;47518 B17856.23;47679 B17856.24;40736 B17856.53;43213 B17856.54;46746 B17856.55;47457 B17856.56;46764 B17856.25;47461 B17856.26;47536 B17856.27;47682 B17856.28;43411 B17856.45;43582 B17856.46;47623 B17856.47;47754 B17856.48;47634 B17856.29;47755 B17856.30;47792 B17856.31;47831 B17856.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15621 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-877147) 67108864, degreeTerms% "15621 1;15626 -1;30731 -1;34557 -1;34560 -1;36743 -1;37788 -2;42723 -2;42729 -2;43467 -2;43035 -1;47009 -1;47011 -1;47213 -1;40508 -1;45972 -1;45975 -1;47279 -1;43211 -2;47456 -2;47459 -2;47681 -2;43583 -1;47756 -1;47757 -1;47832 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15626 B17856.0;30731 B17856.61;34557 B17856.62;34560 B17856.2;36743 B17856.4;37788 B17856.34;42723 B17856.36;42729 B17856.6;43467 B17856.8;37788 B17856.50;42723 B17856.52;42729 B17856.10;43467 B17856.12;43035 B17856.38;47009 B17856.40;47011 B17856.14;47213 B17856.16;40508 B17856.58;45972 B17856.60;45975 B17856.18;47279 B17856.20;43211 B17856.42;47456 B17856.44;47459 B17856.22;47681 B17856.24;43211 B17856.54;47456 B17856.56;47459 B17856.26;47681 B17856.28;43583 B17856.46;47756 B17856.48;47757 B17856.30;47832 B17856.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15621 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-339425) 33554432, degreeTerms% "15621 1;15625 -1;31211 -1;34557 -1;34621 -1;36743 -1;40142 -2;42723 -2;42815 -2;43467 -2;46288 -1;47009 -1;47085 -1;47213 -1;44404 -1;45972 -1;46098 -1;47279 -1;46729 -2;47456 -2;47530 -2;47681 -2;47641 -1;47756 -1;47796 -1;47832 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15625 B17856.0;31211 B17856.63;34557 B17856.62;34621 B17856.3;36743 B17856.4;40142 B17856.35;42723 B17856.36;42815 B17856.7;43467 B17856.8;40142 B17856.51;42723 B17856.52;42815 B17856.64;43467 B17856.12;46288 B17856.39;47009 B17856.40;47085 B17856.15;47213 B17856.16;44404 B17856.59;45972 B17856.60;46098 B17856.19;47279 B17856.20;46729 B17856.43;47456 B17856.44;47530 B17856.23;47681 B17856.24;46729 B17856.55;47456 B17856.56;47530 B17856.65;47681 B17856.28;47641 B17856.66;47756 B17856.48;47796 B17856.31;47832 B17856.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15621 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1106169) 67108864, degreeTerms% "15621 1;15624 -1;31237 -1;34560 -1;34621 -1;36743 -1;40196 -2;42729 -2;42815 -2;43467 -2;46330 -1;47011 -1;47085 -1;47213 -1;44442 -1;45975 -1;46098 -1;47279 -1;46760 -2;47459 -2;47530 -2;47681 -2;47643 -1;47757 -1;47796 -1;47832 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15624 B17856.0;31237 B17856.1;34560 B17856.2;34621 B17856.3;36743 B17856.4;40196 B17856.5;42729 B17856.6;42815 B17856.7;43467 B17856.8;40196 B17856.9;42729 B17856.10;42815 B17856.64;43467 B17856.12;46330 B17856.13;47011 B17856.14;47085 B17856.15;47213 B17856.16;44442 B17856.17;45975 B17856.18;46098 B17856.19;47279 B17856.20;46760 B17856.21;47459 B17856.22;47530 B17856.23;47681 B17856.24;46760 B17856.25;47459 B17856.26;47530 B17856.65;47681 B17856.28;47643 B17856.67;47757 B17856.30;47796 B17856.31;47832 B17856.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15621 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-746019) 67108864, degreeTerms% "15621 1;15623 -1;36957 -1;37788 -1;40142 -1;42723 -1;40196 -1;42729 -1;42815 -1;43467 -1;40618 -1;43035 -1;46288 -1;47009 -1;46330 -1;47011 -1;47085 -1;47213 -1;40732 -1;43211 -1;46729 -1;47456 -1;46760 -1;47459 -1;47530 -1;47681 -1;43424 -1;43583 -1;47641 -1;47756 -1;47643 -1;47757 -1;47796 -1;47832 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15623 B17856.68;36957 B17856.33;37788 B17856.34;40142 B17856.35;42723 B17856.36;40196 B17856.5;42729 B17856.6;42815 B17856.7;43467 B17856.8;40618 B17856.37;43035 B17856.38;46288 B17856.39;47009 B17856.40;46330 B17856.13;47011 B17856.14;47085 B17856.15;47213 B17856.16;40732 B17856.41;43211 B17856.42;46729 B17856.43;47456 B17856.44;46760 B17856.21;47459 B17856.22;47530 B17856.23;47681 B17856.24;43424 B17856.45;43583 B17856.46;47641 B17856.66;47756 B17856.48;47643 B17856.67;47757 B17856.30;47796 B17856.31;47832 B17856.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-746019) 67108864, degreeTerms% "15621 1;15623 -1;36957 -1;37788 -1;40142 -1;42723 -1;40196 -1;42729 -1;42815 -1;43467 -1;40618 -1;43035 -1;46288 -1;47009 -1;46330 -1;47011 -1;47085 -1;47213 -1;40732 -1;43211 -1;46729 -1;47456 -1;46760 -1;47459 -1;47530 -1;47681 -1;43424 -1;43583 -1;47641 -1;47756 -1;47643 -1;47757 -1;47796 -1;47832 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15621 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-588155) 67108864, degreeTerms% "15621 1;15622 -1;38028 -1;40508 -1;44404 -1;45972 -1;44442 -1;45975 -1;46098 -1;47279 -1;40732 -2;43211 -2;46729 -2;47456 -2;46760 -2;47459 -2;47530 -2;47681 -2;43424 -1;43583 -1;47641 -1;47756 -1;47643 -1;47757 -1;47796 -1;47832 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15622 B17856.0;38028 B17856.57;40508 B17856.58;44404 B17856.59;45972 B17856.60;44442 B17856.17;45975 B17856.18;46098 B17856.19;47279 B17856.20;40732 B17856.41;43211 B17856.42;46729 B17856.43;47456 B17856.44;46760 B17856.21;47459 B17856.22;47530 B17856.23;47681 B17856.24;40732 B17856.53;43211 B17856.54;46729 B17856.55;47456 B17856.56;46760 B17856.25;47459 B17856.26;47530 B17856.65;47681 B17856.28;43424 B17856.45;43583 B17856.46;47641 B17856.66;47756 B17856.48;47643 B17856.67;47757 B17856.30;47796 B17856.31;47832 B17856.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15627 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-6201) 16777216, degreeTerms% "15627 1;15631 -1;30732 -1;34561 -2;36745 -1;37785 -2;42726 -4;43468 -2;43032 -1;47012 -2;47214 -1;40510 -1;45978 -2;47283 -1;43208 -2;47454 -4;47684 -2;43581 -1;47753 -2;47833 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15631 B17856.0;30732 B17856.61;34561 B17856.62;34561 B17856.2;36745 B17856.4;37785 B17856.34;42726 B17856.36;42726 B17856.6;43468 B17856.8;37785 B17856.50;42726 B17856.52;42726 B17856.10;43468 B17856.12;43032 B17856.38;47012 B17856.40;47012 B17856.14;47214 B17856.16;40510 B17856.58;45978 B17856.60;45978 B17856.18;47283 B17856.20;43208 B17856.42;47454 B17856.44;47454 B17856.22;47684 B17856.24;43208 B17856.54;47454 B17856.56;47454 B17856.26;47684 B17856.28;43581 B17856.46;47753 B17856.48;47753 B17856.30;47833 B17856.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15627 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-30825) 8388608, degreeTerms% "15627 1;15630 -1;31238 -1;34561 -1;34633 -1;36745 -1;40176 -2;42726 -2;42822 -2;43468 -2;46303 -1;47012 -1;47095 -1;47214 -1;44447 -1;45978 -1;46132 -1;47283 -1;46708 -2;47454 -2;47546 -2;47684 -2;47610 -1;47753 -1;47797 -1;47833 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15630 B17856.69;31238 B17856.63;34561 B17856.62;34633 B17856.3;36745 B17856.4;40176 B17856.35;42726 B17856.36;42822 B17856.7;43468 B17856.8;40176 B17856.51;42726 B17856.52;42822 B17856.64;43468 B17856.12;46303 B17856.39;47012 B17856.40;47095 B17856.15;47214 B17856.16;44447 B17856.59;45978 B17856.60;46132 B17856.19;47283 B17856.20;46708 B17856.43;47454 B17856.44;47546 B17856.70;47684 B17856.24;46708 B17856.55;47454 B17856.56;47546 B17856.27;47684 B17856.28;47610 B17856.66;47753 B17856.48;47797 B17856.71;47833 B17856.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-30825) 8388608, degreeTerms% "15627 1;15630 -1;31238 -1;34561 -1;34633 -1;36745 -1;40176 -2;42726 -2;42822 -2;43468 -2;46303 -1;47012 -1;47095 -1;47214 -1;44447 -1;45978 -1;46132 -1;47283 -1;46708 -2;47454 -2;47546 -2;47684 -2;47610 -1;47753 -1;47797 -1;47833 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15627 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-42547) 67108864, degreeTerms% "15627 1;15629 -1;36934 -1;37785 -1;40176 -2;42726 -2;42822 -1;43468 -1;40588 -1;43032 -1;46303 -2;47012 -2;47095 -1;47214 -1;40706 -1;43208 -1;46708 -2;47454 -2;47546 -1;47684 -1;43391 -1;43581 -1;47610 -2;47753 -2;47797 -1;47833 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15629 B17856.68;36934 B17856.33;37785 B17856.34;40176 B17856.35;42726 B17856.36;40176 B17856.5;42726 B17856.6;42822 B17856.7;43468 B17856.8;40588 B17856.37;43032 B17856.38;46303 B17856.39;47012 B17856.40;46303 B17856.13;47012 B17856.14;47095 B17856.15;47214 B17856.16;40706 B17856.41;43208 B17856.42;46708 B17856.43;47454 B17856.44;46708 B17856.21;47454 B17856.22;47546 B17856.70;47684 B17856.24;43391 B17856.45;43581 B17856.46;47610 B17856.66;47753 B17856.48;47610 B17856.67;47753 B17856.30;47797 B17856.71;47833 B17856.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-42547) 67108864, degreeTerms% "15627 1;15629 -1;36934 -1;37785 -1;40176 -2;42726 -2;42822 -1;43468 -1;40588 -1;43032 -1;46303 -2;47012 -2;47095 -1;47214 -1;40706 -1;43208 -1;46708 -2;47454 -2;47546 -1;47684 -1;43391 -1;43581 -1;47610 -2;47753 -2;47797 -1;47833 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15627 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-312777) 67108864, degreeTerms% "15627 1;15628 -1;38032 -1;40510 -1;44447 -2;45978 -2;46132 -1;47283 -1;40706 -2;43208 -2;46708 -4;47454 -4;47546 -2;47684 -2;43391 -1;43581 -1;47610 -2;47753 -2;47797 -1;47833 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15628 B17856.0;38032 B17856.57;40510 B17856.58;44447 B17856.59;45978 B17856.60;44447 B17856.17;45978 B17856.18;46132 B17856.19;47283 B17856.20;40706 B17856.41;43208 B17856.42;46708 B17856.43;47454 B17856.44;46708 B17856.21;47454 B17856.22;47546 B17856.70;47684 B17856.24;40706 B17856.53;43208 B17856.54;46708 B17856.55;47454 B17856.56;46708 B17856.25;47454 B17856.26;47546 B17856.27;47684 B17856.28;43391 B17856.45;43581 B17856.46;47610 B17856.66;47753 B17856.48;47610 B17856.67;47753 B17856.30;47797 B17856.71;47833 B17856.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17856
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17872

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15632 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-764971) 33554432, degreeTerms% "15632 1;15638 -1;30737 -1;34569 -1;34586 -1;36746 -1;37795 -1;42740 -1;42770 -1;43469 -1;37810 -1;42749 -1;42782 -1;43476 -1;43054 -1;47014 -1;47035 -1;47215 -1;40546 -1;46016 -1;46036 -1;47284 -1;43248 -1;47474 -1;47480 -1;47686 -1;43267 -1;47496 -1;47503 -1;47697 -1;43594 -1;47765 -1;47771 -1;47834 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15638 B17856.0;30737 B17856.61;34569 B17856.62;34586 B17856.2;36746 B17856.4;37795 B17856.34;42740 B17856.36;42770 B17856.6;43469 B17856.8;37810 B17856.50;42749 B17856.52;42782 B17856.10;43476 B17856.12;43054 B17856.38;47014 B17856.40;47035 B17856.14;47215 B17856.16;40546 B17856.58;46016 B17856.60;46036 B17856.18;47284 B17856.72;43248 B17856.42;47474 B17856.73;47480 B17856.22;47686 B17856.24;43267 B17856.54;47496 B17856.74;47503 B17856.75;47697 B17856.76;43594 B17856.46;47765 B17856.48;47771 B17856.30;47834 B17856.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15632 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1643795) 67108864, degreeTerms% "15632 1;15637 -1;31195 -1;34569 -1;34604 -1;36746 -1;40095 -1;42740 -1;42785 -1;43469 -1;40122 -1;42749 -1;42800 -1;43476 -1;46256 -1;47014 -1;47060 -1;47215 -1;44421 -1;46016 -1;46112 -1;47284 -1;46660 -1;47474 -1;47505 -1;47686 -1;46744 -1;47496 -1;47533 -1;47697 -1;47614 -1;47765 -1;47784 -1;47834 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15637 B17856.0;31195 B17856.63;34569 B17856.62;34604 B17856.3;36746 B17856.4;40095 B17856.35;42740 B17856.36;42785 B17856.7;43469 B17856.8;40122 B17856.51;42749 B17856.52;42800 B17856.11;43476 B17856.12;46256 B17856.39;47014 B17856.40;47060 B17856.15;47215 B17856.16;44421 B17856.59;46016 B17856.60;46112 B17856.19;47284 B17856.72;46660 B17856.43;47474 B17856.73;47505 B17856.23;47686 B17856.24;46744 B17856.55;47496 B17856.74;47533 B17856.27;47697 B17856.76;47614 B17856.47;47765 B17856.48;47784 B17856.31;47834 B17856.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15632 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-812189) 33554432, degreeTerms% "15632 1;15636 -1;31239 -1;34586 -1;34604 -1;36746 -1;40164 -1;42770 -1;42785 -1;43469 -1;40197 -1;42782 -1;42800 -1;43476 -1;46314 -1;47035 -1;47060 -1;47215 -1;44468 -1;46036 -1;46112 -1;47284 -1;46689 -1;47480 -1;47505 -1;47686 -1;46779 -1;47503 -1;47533 -1;47697 -1;47629 -1;47771 -1;47784 -1;47834 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15636 B17856.0;31239 B17856.1;34586 B17856.2;34604 B17856.3;36746 B17856.4;40164 B17856.5;42770 B17856.6;42785 B17856.7;43469 B17856.8;40197 B17856.9;42782 B17856.10;42800 B17856.11;43476 B17856.12;46314 B17856.13;47035 B17856.14;47060 B17856.15;47215 B17856.16;44468 B17856.17;46036 B17856.18;46112 B17856.19;47284 B17856.72;46689 B17856.21;47480 B17856.22;47505 B17856.23;47686 B17856.24;46779 B17856.25;47503 B17856.75;47533 B17856.27;47697 B17856.76;47629 B17856.29;47771 B17856.30;47784 B17856.31;47834 B17856.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15632 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-428467) 16777216, degreeTerms% "15632 1;15635 -1;36918 -1;37795 -1;40095 -1;42740 -1;40164 -1;42770 -1;42785 -1;43469 -1;40600 -1;43054 -1;46256 -1;47014 -1;46314 -1;47035 -1;47060 -1;47215 -1;40712 -1;43248 -1;46660 -1;47474 -1;46689 -1;47480 -1;47505 -1;47686 -1;43405 -1;43594 -1;47614 -1;47765 -1;47629 -1;47771 -1;47784 -1;47834 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15635 B17856.0;36918 B17856.33;37795 B17856.34;40095 B17856.35;42740 B17856.36;40164 B17856.5;42770 B17856.6;42785 B17856.7;43469 B17856.8;40600 B17856.37;43054 B17856.38;46256 B17856.39;47014 B17856.40;46314 B17856.13;47035 B17856.14;47060 B17856.15;47215 B17856.16;40712 B17856.41;43248 B17856.42;46660 B17856.43;47474 B17856.73;46689 B17856.21;47480 B17856.22;47505 B17856.23;47686 B17856.24;43405 B17856.45;43594 B17856.46;47614 B17856.47;47765 B17856.48;47629 B17856.29;47771 B17856.30;47784 B17856.31;47834 B17856.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15632 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1628089) 67108864, degreeTerms% "15632 1;15634 -1;36958 -1;37810 -1;40122 -1;42749 -1;40197 -1;42782 -1;42800 -1;43476 -1;40600 -1;43054 -1;46256 -1;47014 -1;46314 -1;47035 -1;47060 -1;47215 -1;40756 -1;43267 -1;46744 -1;47496 -1;46779 -1;47503 -1;47533 -1;47697 -1;43405 -1;43594 -1;47614 -1;47765 -1;47629 -1;47771 -1;47784 -1;47834 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15634 B17856.0;36958 B17856.49;37810 B17856.50;40122 B17856.51;42749 B17856.52;40197 B17856.9;42782 B17856.10;42800 B17856.11;43476 B17856.12;40600 B17856.37;43054 B17856.38;46256 B17856.39;47014 B17856.40;46314 B17856.13;47035 B17856.14;47060 B17856.15;47215 B17856.16;40756 B17856.53;43267 B17856.54;46744 B17856.55;47496 B17856.74;46779 B17856.25;47503 B17856.75;47533 B17856.27;47697 B17856.76;43405 B17856.45;43594 B17856.46;47614 B17856.47;47765 B17856.48;47629 B17856.29;47771 B17856.30;47784 B17856.31;47834 B17856.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15632 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1354545) 67108864, degreeTerms% "15632 1;15633 -1;38061 -1;40546 -1;44421 -1;46016 -1;44468 -1;46036 -1;46112 -1;47284 -1;40712 -1;43248 -1;46660 -1;47474 -1;46689 -1;47480 -1;47505 -1;47686 -1;40756 -1;43267 -1;46744 -1;47496 -1;46779 -1;47503 -1;47533 -1;47697 -1;43405 -1;43594 -1;47614 -1;47765 -1;47629 -1;47771 -1;47784 -1;47834 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15633 B17856.0;38061 B17856.57;40546 B17856.58;44421 B17856.59;46016 B17856.60;44468 B17856.17;46036 B17856.18;46112 B17856.19;47284 B17856.72;40712 B17856.41;43248 B17856.42;46660 B17856.43;47474 B17856.73;46689 B17856.21;47480 B17856.22;47505 B17856.23;47686 B17856.24;40756 B17856.53;43267 B17856.54;46744 B17856.55;47496 B17856.74;46779 B17856.25;47503 B17856.75;47533 B17856.27;47697 B17856.76;43405 B17856.45;43594 B17856.46;47614 B17856.47;47765 B17856.48;47629 B17856.29;47771 B17856.30;47784 B17856.31;47834 B17856.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15639 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2398881) 67108864, degreeTerms% "15639 1;15644 -1;30738 -1;34570 -1;34587 -1;36747 -1;37799 -2;42741 -2;42773 -2;43470 -2;43057 -1;47015 -1;47036 -1;47216 -1;40548 -1;46017 -1;46037 -1;47286 -1;43254 -2;47477 -2;47488 -2;47689 -2;43596 -1;47766 -1;47772 -1;47835 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15644 B17856.0;30738 B17856.61;34570 B17856.62;34587 B17856.2;36747 B17856.4;37799 B17856.34;42741 B17856.36;42773 B17856.6;43470 B17856.8;37799 B17856.50;42741 B17856.52;42773 B17856.10;43470 B17856.12;43057 B17856.38;47015 B17856.40;47036 B17856.14;47216 B17856.16;40548 B17856.58;46017 B17856.60;46037 B17856.18;47286 B17856.72;43254 B17856.42;47477 B17856.73;47488 B17856.22;47689 B17856.24;43254 B17856.54;47477 B17856.74;47488 B17856.26;47689 B17856.28;43596 B17856.46;47766 B17856.77;47772 B17856.30;47835 B17856.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15639 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1620863) 67108864, degreeTerms% "15639 1;15643 -1;31196 -1;34570 -1;34605 -1;36747 -1;40097 -2;42741 -2;42787 -2;43470 -2;46257 -1;47015 -1;47061 -1;47216 -1;44422 -1;46017 -1;46113 -1;47286 -1;46667 -2;47477 -2;47509 -2;47689 -2;47618 -1;47766 -1;47785 -1;47835 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15643 B17856.0;31196 B17856.63;34570 B17856.62;34605 B17856.3;36747 B17856.4;40097 B17856.35;42741 B17856.36;42787 B17856.7;43470 B17856.8;40097 B17856.51;42741 B17856.52;42787 B17856.64;43470 B17856.12;46257 B17856.39;47015 B17856.40;47061 B17856.15;47216 B17856.16;44422 B17856.59;46017 B17856.60;46113 B17856.19;47286 B17856.72;46667 B17856.43;47477 B17856.73;47509 B17856.23;47689 B17856.24;46667 B17856.55;47477 B17856.74;47509 B17856.65;47689 B17856.28;47618 B17856.47;47766 B17856.77;47785 B17856.31;47835 B17856.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15639 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1610789) 67108864, degreeTerms% "15639 1;15642 -1;31240 -1;34587 -1;34605 -1;36747 -1;40170 -2;42773 -2;42787 -2;43470 -2;46316 -1;47036 -1;47061 -1;47216 -1;44469 -1;46037 -1;46113 -1;47286 -1;46701 -2;47488 -2;47509 -2;47689 -2;47631 -1;47772 -1;47785 -1;47835 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15642 B17856.0;31240 B17856.1;34587 B17856.2;34605 B17856.3;36747 B17856.4;40170 B17856.5;42773 B17856.6;42787 B17856.7;43470 B17856.8;40170 B17856.9;42773 B17856.10;42787 B17856.64;43470 B17856.12;46316 B17856.13;47036 B17856.14;47061 B17856.15;47216 B17856.16;44469 B17856.17;46037 B17856.18;46113 B17856.19;47286 B17856.72;46701 B17856.21;47488 B17856.22;47509 B17856.23;47689 B17856.24;46701 B17856.25;47488 B17856.26;47509 B17856.65;47689 B17856.28;47631 B17856.29;47772 B17856.30;47785 B17856.31;47835 B17856.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15639 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1683189) 67108864, degreeTerms% "15639 1;15641 -1;36926 -1;37799 -1;40097 -1;42741 -1;40170 -1;42773 -1;42787 -1;43470 -1;40603 -1;43057 -1;46257 -1;47015 -1;46316 -1;47036 -1;47061 -1;47216 -1;40722 -1;43254 -1;46667 -1;47477 -1;46701 -1;47488 -1;47509 -1;47689 -1;43408 -1;43596 -1;47618 -1;47766 -1;47631 -1;47772 -1;47785 -1;47835 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15641 B17856.68;36926 B17856.33;37799 B17856.34;40097 B17856.35;42741 B17856.36;40170 B17856.5;42773 B17856.6;42787 B17856.7;43470 B17856.8;40603 B17856.37;43057 B17856.38;46257 B17856.39;47015 B17856.40;46316 B17856.13;47036 B17856.14;47061 B17856.15;47216 B17856.16;40722 B17856.41;43254 B17856.42;46667 B17856.43;47477 B17856.73;46701 B17856.21;47488 B17856.22;47509 B17856.23;47689 B17856.24;43408 B17856.45;43596 B17856.46;47618 B17856.47;47766 B17856.77;47631 B17856.29;47772 B17856.30;47785 B17856.31;47835 B17856.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1683189) 67108864, degreeTerms% "15639 1;15641 -1;36926 -1;37799 -1;40097 -1;42741 -1;40170 -1;42773 -1;42787 -1;43470 -1;40603 -1;43057 -1;46257 -1;47015 -1;46316 -1;47036 -1;47061 -1;47216 -1;40722 -1;43254 -1;46667 -1;47477 -1;46701 -1;47488 -1;47509 -1;47689 -1;43408 -1;43596 -1;47618 -1;47766 -1;47631 -1;47772 -1;47785 -1;47835 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15639 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-828277) 33554432, degreeTerms% "15639 1;15640 -1;38063 -1;40548 -1;44422 -1;46017 -1;44469 -1;46037 -1;46113 -1;47286 -1;40722 -2;43254 -2;46667 -2;47477 -2;46701 -2;47488 -2;47509 -2;47689 -2;43408 -1;43596 -1;47618 -1;47766 -1;47631 -1;47772 -1;47785 -1;47835 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15640 B17856.0;38063 B17856.57;40548 B17856.58;44422 B17856.59;46017 B17856.60;44469 B17856.17;46037 B17856.18;46113 B17856.19;47286 B17856.72;40722 B17856.41;43254 B17856.42;46667 B17856.43;47477 B17856.73;46701 B17856.21;47488 B17856.22;47509 B17856.23;47689 B17856.24;40722 B17856.53;43254 B17856.54;46667 B17856.55;47477 B17856.74;46701 B17856.25;47488 B17856.26;47509 B17856.65;47689 B17856.28;43408 B17856.45;43596 B17856.46;47618 B17856.47;47766 B17856.77;47631 B17856.29;47772 B17856.30;47785 B17856.31;47835 B17856.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15645 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1518797) 67108864, degreeTerms% "15645 1;15651 -1;30739 -1;34571 -1;34588 -1;36748 -1;37800 -1;42742 -1;42774 -1;43471 -1;37811 -1;42750 -1;42783 -1;43478 -1;43060 -1;47017 -1;47037 -1;47217 -1;40539 -1;46010 -1;46031 -1;47285 -1;43251 -1;47475 -1;47486 -1;47688 -1;43263 -1;47482 -1;47502 -1;47698 -1;43598 -1;47767 -1;47774 -1;47836 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15651 B17856.0;30739 B17856.61;34571 B17856.62;34588 B17856.2;36748 B17856.4;37800 B17856.34;42742 B17856.36;42774 B17856.6;43471 B17856.8;37811 B17856.50;42750 B17856.52;42783 B17856.10;43478 B17856.12;43060 B17856.38;47017 B17856.40;47037 B17856.14;47217 B17856.16;40539 B17856.58;46010 B17856.60;46031 B17856.18;47285 B17856.20;43251 B17856.42;47475 B17856.73;47486 B17856.22;47688 B17856.24;43263 B17856.54;47482 B17856.74;47502 B17856.75;47698 B17856.28;43598 B17856.46;47767 B17856.77;47774 B17856.30;47836 B17856.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15645 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-817199) 67108864, degreeTerms% "15645 1;15650 -1;31197 -1;34571 -1;34606 -1;36748 -1;40098 -1;42742 -1;42788 -1;43471 -1;40123 -1;42750 -1;42801 -1;43478 -1;46259 -1;47017 -1;47063 -1;47217 -1;44402 -1;46010 -1;46092 -1;47285 -1;46665 -1;47475 -1;47507 -1;47688 -1;46727 -1;47482 -1;47523 -1;47698 -1;47622 -1;47767 -1;47786 -1;47836 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15650 B17856.0;31197 B17856.63;34571 B17856.62;34606 B17856.3;36748 B17856.4;40098 B17856.35;42742 B17856.36;42788 B17856.7;43471 B17856.8;40123 B17856.51;42750 B17856.52;42801 B17856.64;43478 B17856.12;46259 B17856.39;47017 B17856.40;47063 B17856.15;47217 B17856.16;44402 B17856.59;46010 B17856.60;46092 B17856.19;47285 B17856.20;46665 B17856.43;47475 B17856.73;47507 B17856.23;47688 B17856.24;46727 B17856.55;47482 B17856.74;47523 B17856.65;47698 B17856.28;47622 B17856.47;47767 B17856.77;47786 B17856.31;47836 B17856.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15645 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-83351) 4194304, degreeTerms% "15645 1;15649 -1;31241 -1;34588 -1;34606 -1;36748 -1;40171 -1;42774 -1;42788 -1;43471 -1;40198 -1;42783 -1;42801 -1;43478 -1;46320 -1;47037 -1;47063 -1;47217 -1;44452 -1;46031 -1;46092 -1;47285 -1;46697 -1;47486 -1;47507 -1;47688 -1;46769 -1;47502 -1;47523 -1;47698 -1;47635 -1;47774 -1;47786 -1;47836 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15649 B17856.0;31241 B17856.1;34588 B17856.2;34606 B17856.3;36748 B17856.4;40171 B17856.5;42774 B17856.6;42788 B17856.7;43471 B17856.8;40198 B17856.9;42783 B17856.10;42801 B17856.64;43478 B17856.12;46320 B17856.13;47037 B17856.14;47063 B17856.15;47217 B17856.16;44452 B17856.17;46031 B17856.18;46092 B17856.19;47285 B17856.20;46697 B17856.21;47486 B17856.22;47507 B17856.23;47688 B17856.24;46769 B17856.25;47502 B17856.75;47523 B17856.65;47698 B17856.28;47635 B17856.29;47774 B17856.30;47786 B17856.31;47836 B17856.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15645 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-640891) 67108864, degreeTerms% "15645 1;15648 -1;36927 -1;37800 -1;40098 -1;42742 -1;40171 -1;42774 -1;42788 -1;43471 -1;40609 -1;43060 -1;46259 -1;47017 -1;46320 -1;47037 -1;47063 -1;47217 -1;40716 -1;43251 -1;46665 -1;47475 -1;46697 -1;47486 -1;47507 -1;47688 -1;43412 -1;43598 -1;47622 -1;47767 -1;47635 -1;47774 -1;47786 -1;47836 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15648 B17856.0;36927 B17856.33;37800 B17856.34;40098 B17856.35;42742 B17856.36;40171 B17856.5;42774 B17856.6;42788 B17856.7;43471 B17856.8;40609 B17856.37;43060 B17856.38;46259 B17856.39;47017 B17856.40;46320 B17856.13;47037 B17856.14;47063 B17856.15;47217 B17856.16;40716 B17856.41;43251 B17856.42;46665 B17856.43;47475 B17856.73;46697 B17856.21;47486 B17856.22;47507 B17856.23;47688 B17856.24;43412 B17856.45;43598 B17856.46;47622 B17856.47;47767 B17856.77;47635 B17856.29;47774 B17856.30;47786 B17856.31;47836 B17856.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17872
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17888

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15645 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1544779) 67108864, degreeTerms% "15645 1;15647 -1;36959 -1;37811 -1;40123 -1;42750 -1;40198 -1;42783 -1;42801 -1;43478 -1;40609 -1;43060 -1;46259 -1;47017 -1;46320 -1;47037 -1;47063 -1;47217 -1;40743 -1;43263 -1;46727 -1;47482 -1;46769 -1;47502 -1;47523 -1;47698 -1;43412 -1;43598 -1;47622 -1;47767 -1;47635 -1;47774 -1;47786 -1;47836 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15647 B17856.0;36959 B17856.49;37811 B17856.50;40123 B17856.51;42750 B17856.52;40198 B17856.9;42783 B17856.10;42801 B17856.64;43478 B17856.12;40609 B17856.37;43060 B17856.38;46259 B17856.39;47017 B17856.40;46320 B17856.13;47037 B17856.14;47063 B17856.15;47217 B17856.16;40743 B17856.53;43263 B17856.54;46727 B17856.55;47482 B17856.74;46769 B17856.25;47502 B17856.75;47523 B17856.65;47698 B17856.28;43412 B17856.45;43598 B17856.46;47622 B17856.47;47767 B17856.77;47635 B17856.29;47774 B17856.30;47786 B17856.31;47836 B17856.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15645 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1347885) 67108864, degreeTerms% "15645 1;15646 -1;38041 -1;40539 -1;44402 -1;46010 -1;44452 -1;46031 -1;46092 -1;47285 -1;40716 -1;43251 -1;46665 -1;47475 -1;46697 -1;47486 -1;47507 -1;47688 -1;40743 -1;43263 -1;46727 -1;47482 -1;46769 -1;47502 -1;47523 -1;47698 -1;43412 -1;43598 -1;47622 -1;47767 -1;47635 -1;47774 -1;47786 -1;47836 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15646 B17856.0;38041 B17856.57;40539 B17856.58;44402 B17856.59;46010 B17856.60;44452 B17856.17;46031 B17856.18;46092 B17856.19;47285 B17856.20;40716 B17856.41;43251 B17856.42;46665 B17856.43;47475 B17856.73;46697 B17856.21;47486 B17856.22;47507 B17856.23;47688 B17856.24;40743 B17856.53;43263 B17856.54;46727 B17856.55;47482 B17856.74;46769 B17856.25;47502 B17856.75;47523 B17856.65;47698 B17856.28;43412 B17856.45;43598 B17856.46;47622 B17856.47;47767 B17856.77;47635 B17856.29;47774 B17856.30;47786 B17856.31;47836 B17856.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15652 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-155583) 8388608, degreeTerms% "15652 1;15657 -1;30740 -1;34573 -2;36749 -1;37796 -1;42744 -2;43472 -1;37812 -1;42755 -2;43479 -1;43055 -1;47018 -2;47218 -1;40547 -1;46021 -2;47287 -1;43249 -1;47475 -2;47690 -1;43268 -1;47499 -2;47699 -1;43595 -1;47767 -2;47837 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15657 B17856.0;30740 B17856.61;34573 B17856.62;34573 B17856.2;36749 B17856.4;37796 B17856.34;42744 B17856.36;42744 B17856.6;43472 B17856.8;37812 B17856.50;42755 B17856.52;42755 B17856.10;43479 B17856.12;43055 B17856.38;47018 B17856.40;47018 B17856.14;47218 B17856.16;40547 B17856.58;46021 B17856.60;46021 B17856.18;47287 B17856.72;43249 B17856.42;47475 B17856.44;47475 B17856.22;47690 B17856.24;43268 B17856.54;47499 B17856.74;47499 B17856.75;47699 B17856.76;43595 B17856.46;47767 B17856.48;47767 B17856.30;47837 B17856.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15652 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-850423) 67108864, degreeTerms% "15652 1;15656 -1;31203 -1;34573 -1;34608 -1;36749 -1;40101 -1;42744 -1;42790 -1;43472 -1;40132 -1;42755 -1;42802 -1;43479 -1;46263 -1;47018 -1;47064 -1;47218 -1;44430 -1;46021 -1;46115 -1;47287 -1;46662 -1;47475 -1;47510 -1;47690 -1;46751 -1;47499 -1;47534 -1;47699 -1;47616 -1;47767 -1;47787 -1;47837 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15656 B17856.69;31203 B17856.63;34573 B17856.62;34608 B17856.3;36749 B17856.4;40101 B17856.35;42744 B17856.36;42790 B17856.7;43472 B17856.8;40132 B17856.51;42755 B17856.52;42802 B17856.11;43479 B17856.12;46263 B17856.39;47018 B17856.40;47064 B17856.15;47218 B17856.16;44430 B17856.59;46021 B17856.60;46115 B17856.19;47287 B17856.72;46662 B17856.43;47475 B17856.44;47510 B17856.23;47690 B17856.24;46751 B17856.55;47499 B17856.74;47534 B17856.27;47699 B17856.76;47616 B17856.47;47767 B17856.48;47787 B17856.31;47837 B17856.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-850423) 67108864, degreeTerms% "15652 1;15656 -1;31203 -1;34573 -1;34608 -1;36749 -1;40101 -1;42744 -1;42790 -1;43472 -1;40132 -1;42755 -1;42802 -1;43479 -1;46263 -1;47018 -1;47064 -1;47218 -1;44430 -1;46021 -1;46115 -1;47287 -1;46662 -1;47475 -1;47510 -1;47690 -1;46751 -1;47499 -1;47534 -1;47699 -1;47616 -1;47767 -1;47787 -1;47837 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15652 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-484721) 67108864, degreeTerms% "15652 1;15655 -1;36919 -1;37796 -1;40101 -2;42744 -2;42790 -1;43472 -1;40601 -1;43055 -1;46263 -2;47018 -2;47064 -1;47218 -1;40713 -1;43249 -1;46662 -2;47475 -2;47510 -1;47690 -1;43406 -1;43595 -1;47616 -2;47767 -2;47787 -1;47837 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15655 B17856.0;36919 B17856.33;37796 B17856.34;40101 B17856.35;42744 B17856.36;40101 B17856.5;42744 B17856.6;42790 B17856.7;43472 B17856.8;40601 B17856.37;43055 B17856.38;46263 B17856.39;47018 B17856.40;46263 B17856.13;47018 B17856.14;47064 B17856.15;47218 B17856.16;40713 B17856.41;43249 B17856.42;46662 B17856.43;47475 B17856.44;46662 B17856.21;47475 B17856.22;47510 B17856.23;47690 B17856.24;43406 B17856.45;43595 B17856.46;47616 B17856.47;47767 B17856.48;47616 B17856.29;47767 B17856.30;47787 B17856.31;47837 B17856.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15652 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-976751) 67108864, degreeTerms% "15652 1;15654 -1;36960 -1;37812 -1;40132 -2;42755 -2;42802 -1;43479 -1;40601 -1;43055 -1;46263 -2;47018 -2;47064 -1;47218 -1;40757 -1;43268 -1;46751 -2;47499 -2;47534 -1;47699 -1;43406 -1;43595 -1;47616 -2;47767 -2;47787 -1;47837 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15654 B17856.0;36960 B17856.49;37812 B17856.50;40132 B17856.51;42755 B17856.52;40132 B17856.9;42755 B17856.10;42802 B17856.11;43479 B17856.12;40601 B17856.37;43055 B17856.38;46263 B17856.39;47018 B17856.40;46263 B17856.13;47018 B17856.14;47064 B17856.15;47218 B17856.16;40757 B17856.53;43268 B17856.54;46751 B17856.55;47499 B17856.74;46751 B17856.25;47499 B17856.75;47534 B17856.27;47699 B17856.76;43406 B17856.45;43595 B17856.46;47616 B17856.47;47767 B17856.48;47616 B17856.29;47767 B17856.30;47787 B17856.31;47837 B17856.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15652 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-998781) 67108864, degreeTerms% "15652 1;15653 -1;38062 -1;40547 -1;44430 -2;46021 -2;46115 -1;47287 -1;40713 -1;43249 -1;46662 -2;47475 -2;47510 -1;47690 -1;40757 -1;43268 -1;46751 -2;47499 -2;47534 -1;47699 -1;43406 -1;43595 -1;47616 -2;47767 -2;47787 -1;47837 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15653 B17856.0;38062 B17856.57;40547 B17856.58;44430 B17856.59;46021 B17856.60;44430 B17856.17;46021 B17856.18;46115 B17856.19;47287 B17856.72;40713 B17856.41;43249 B17856.42;46662 B17856.43;47475 B17856.44;46662 B17856.21;47475 B17856.22;47510 B17856.23;47690 B17856.24;40757 B17856.53;43268 B17856.54;46751 B17856.55;47499 B17856.74;46751 B17856.25;47499 B17856.75;47534 B17856.27;47699 B17856.76;43406 B17856.45;43595 B17856.46;47616 B17856.47;47767 B17856.48;47616 B17856.29;47767 B17856.30;47787 B17856.31;47837 B17856.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15658 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-937715) 67108864, degreeTerms% "15658 1;15662 -1;30741 -1;34574 -2;36750 -1;37801 -2;42747 -2;42752 -2;43473 -2;43058 -1;47019 -2;47219 -1;40549 -1;46022 -2;47289 -1;43255 -2;47479 -2;47484 -2;47693 -2;43597 -1;47769 -2;47838 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15662 B17856.0;30741 B17856.61;34574 B17856.62;34574 B17856.78;36750 B17856.4;37801 B17856.34;42747 B17856.36;42752 B17856.6;43473 B17856.8;37801 B17856.79;42752 B17856.52;42747 B17856.10;43473 B17856.80;43058 B17856.38;47019 B17856.40;47019 B17856.81;47219 B17856.16;40549 B17856.58;46022 B17856.60;46022 B17856.82;47289 B17856.72;43255 B17856.42;47479 B17856.73;47484 B17856.22;47693 B17856.24;43255 B17856.83;47484 B17856.56;47479 B17856.75;47693 B17856.84;43597 B17856.46;47769 B17856.48;47769 B17856.85;47838 B17856.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15658 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-117651) 8388608, degreeTerms% "15658 1;15661 -1;31204 -1;34574 -1;34609 -1;36750 -1;40107 -1;42747 -1;42792 -2;43473 -2;40126 -1;42752 -1;46266 -1;47019 -1;47065 -1;47219 -1;44431 -1;46022 -1;46116 -1;47289 -1;46674 -1;47479 -1;47514 -2;47693 -2;46694 -1;47484 -1;47620 -1;47769 -1;47788 -1;47838 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15661 B17856.86;31204 B17856.63;34574 B17856.62;34609 B17856.3;36750 B17856.4;40107 B17856.35;42747 B17856.36;42792 B17856.7;43473 B17856.8;40126 B17856.51;42752 B17856.52;42792 B17856.87;43473 B17856.80;46266 B17856.39;47019 B17856.40;47065 B17856.15;47219 B17856.16;44431 B17856.59;46022 B17856.60;46116 B17856.19;47289 B17856.72;46674 B17856.43;47479 B17856.73;47514 B17856.23;47693 B17856.24;46694 B17856.55;47484 B17856.56;47514 B17856.88;47693 B17856.84;47620 B17856.47;47769 B17856.48;47788 B17856.31;47838 B17856.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15658 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-117651) 8388608, degreeTerms% "15658 1;15661 -1;31204 -1;34574 -1;34609 -1;36750 -1;40126 -1;42752 -1;42792 -2;43473 -2;40107 -1;42747 -1;46266 -1;47019 -1;47065 -1;47219 -1;44431 -1;46022 -1;46116 -1;47289 -1;46694 -1;47484 -1;47514 -2;47693 -2;46674 -1;47479 -1;47620 -1;47769 -1;47788 -1;47838 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15661 B17856.86;31204 B17856.63;34574 B17856.62;34609 B17856.3;36750 B17856.4;40107 B17856.35;42747 B17856.36;42792 B17856.7;43473 B17856.8;40126 B17856.51;42752 B17856.52;42792 B17856.87;43473 B17856.80;46266 B17856.39;47019 B17856.40;47065 B17856.15;47219 B17856.16;44431 B17856.59;46022 B17856.60;46116 B17856.19;47289 B17856.72;46674 B17856.43;47479 B17856.73;47514 B17856.23;47693 B17856.24;46694 B17856.55;47484 B17856.56;47514 B17856.88;47693 B17856.84;47620 B17856.47;47769 B17856.48;47788 B17856.31;47838 B17856.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15658 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-914579) 67108864, degreeTerms% "15658 1;15660 -1;36928 -1;37801 -1;40107 -1;42747 -1;40126 -1;42752 -1;42792 -1;43473 -1;40604 -1;43058 -1;46266 -2;47019 -2;47065 -1;47219 -1;40723 -1;43255 -1;46674 -1;47479 -1;46694 -1;47484 -1;47514 -1;47693 -1;43409 -1;43597 -1;47620 -2;47769 -2;47788 -1;47838 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15660 B17856.86;36928 B17856.33;37801 B17856.34;40107 B17856.35;42747 B17856.36;40126 B17856.5;42752 B17856.6;42792 B17856.7;43473 B17856.8;40604 B17856.37;43058 B17856.38;46266 B17856.39;47019 B17856.40;46266 B17856.89;47019 B17856.81;47065 B17856.15;47219 B17856.16;40723 B17856.41;43255 B17856.42;46674 B17856.43;47479 B17856.73;46694 B17856.21;47484 B17856.22;47514 B17856.23;47693 B17856.24;43409 B17856.45;43597 B17856.46;47620 B17856.47;47769 B17856.48;47620 B17856.90;47769 B17856.85;47788 B17856.31;47838 B17856.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15658 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-914579) 67108864, degreeTerms% "15658 1;15660 -1;36928 -1;37801 -1;40126 -1;42752 -1;40107 -1;42747 -1;42792 -1;43473 -1;40604 -1;43058 -1;46266 -2;47019 -2;47065 -1;47219 -1;40723 -1;43255 -1;46694 -1;47484 -1;46674 -1;47479 -1;47514 -1;47693 -1;43409 -1;43597 -1;47620 -2;47769 -2;47788 -1;47838 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15660 B17856.86;36928 B17856.33;37801 B17856.34;40107 B17856.35;42747 B17856.36;40126 B17856.5;42752 B17856.6;42792 B17856.7;43473 B17856.8;40604 B17856.37;43058 B17856.38;46266 B17856.39;47019 B17856.40;46266 B17856.89;47019 B17856.81;47065 B17856.15;47219 B17856.16;40723 B17856.41;43255 B17856.42;46674 B17856.43;47479 B17856.73;46694 B17856.21;47484 B17856.22;47514 B17856.23;47693 B17856.24;43409 B17856.45;43597 B17856.46;47620 B17856.47;47769 B17856.48;47620 B17856.90;47769 B17856.85;47788 B17856.31;47838 B17856.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15658 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-398459) 33554432, degreeTerms% "15658 1;15659 -1;38064 -1;40549 -1;44431 -2;46022 -2;46116 -1;47289 -1;40723 -2;43255 -2;46674 -2;47479 -2;46694 -2;47484 -2;47514 -2;47693 -2;43409 -1;43597 -1;47620 -2;47769 -2;47788 -1;47838 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15659 B17856.0;38064 B17856.57;40549 B17856.58;44431 B17856.59;46022 B17856.60;44431 B17856.91;46022 B17856.82;46116 B17856.19;47289 B17856.72;40723 B17856.41;43255 B17856.42;46674 B17856.43;47479 B17856.73;46694 B17856.21;47484 B17856.22;47514 B17856.23;47693 B17856.24;40723 B17856.92;43255 B17856.83;46694 B17856.55;47484 B17856.56;46674 B17856.25;47479 B17856.75;47514 B17856.88;47693 B17856.84;43409 B17856.45;43597 B17856.46;47620 B17856.47;47769 B17856.48;47620 B17856.90;47769 B17856.85;47788 B17856.31;47838 B17856.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15663 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1330363) 67108864, degreeTerms% "15663 1;15669 -1;30742 -1;34575 -1;34579 -1;36751 -1;37802 -1;42748 -1;42759 -1;43474 -1;37813 -1;42756 -1;42762 -1;43481 -1;43061 -1;47020 -1;47031 -1;47220 -1;40540 -1;46019 -1;46014 -1;47288 -1;43252 -1;47478 -1;47483 -1;47692 -1;43264 -1;47498 -1;47487 -1;47700 -1;43599 -1;47770 -1;47773 -1;47839 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15669 B17856.0;30742 B17856.61;34575 B17856.62;34579 B17856.2;36751 B17856.4;37802 B17856.34;42748 B17856.36;42759 B17856.6;43474 B17856.8;37813 B17856.50;42756 B17856.52;42762 B17856.10;43481 B17856.12;43061 B17856.38;47020 B17856.40;47031 B17856.14;47220 B17856.16;40540 B17856.93;46019 B17856.60;46014 B17856.18;47288 B17856.72;43252 B17856.42;47478 B17856.73;47483 B17856.94;47692 B17856.24;43264 B17856.83;47498 B17856.74;47487 B17856.75;47700 B17856.76;43599 B17856.46;47770 B17856.48;47773 B17856.30;47839 B17856.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15663 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-185467) 8388608, degreeTerms% "15663 1;15668 -1;31205 -1;34575 -1;34610 -1;36751 -1;40108 -1;42748 -1;42793 -1;43474 -1;40133 -1;42756 -1;42803 -1;43481 -1;46270 -1;47020 -1;47067 -1;47220 -1;44425 -1;46019 -1;46096 -1;47288 -1;46670 -1;47478 -1;47512 -1;47692 -1;46747 -1;47498 -1;47526 -1;47700 -1;47624 -1;47770 -1;47789 -1;47839 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15668 B17856.0;31205 B17856.63;34575 B17856.62;34610 B17856.3;36751 B17856.4;40108 B17856.35;42748 B17856.36;42793 B17856.7;43474 B17856.8;40133 B17856.51;42756 B17856.52;42803 B17856.64;43481 B17856.12;46270 B17856.39;47020 B17856.40;47067 B17856.15;47220 B17856.16;44425 B17856.59;46019 B17856.60;46096 B17856.95;47288 B17856.72;46670 B17856.43;47478 B17856.73;47512 B17856.23;47692 B17856.24;46747 B17856.55;47498 B17856.74;47526 B17856.88;47700 B17856.76;47624 B17856.47;47770 B17856.48;47789 B17856.31;47839 B17856.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17888
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17904

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15663 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1227447) 67108864, degreeTerms% "15663 1;15667 -1;31212 -1;34579 -1;34610 -1;36751 -1;40137 -1;42759 -1;42793 -1;43474 -1;40143 -1;42762 -1;42803 -1;43481 -1;46285 -1;47031 -1;47067 -1;47220 -1;44409 -1;46014 -1;46096 -1;47288 -1;46692 -1;47483 -1;47512 -1;47692 -1;46734 -1;47487 -1;47526 -1;47700 -1;47633 -1;47773 -1;47789 -1;47839 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15667 B17856.0;31212 B17856.1;34579 B17856.2;34610 B17856.3;36751 B17856.4;40137 B17856.5;42759 B17856.6;42793 B17856.7;43474 B17856.8;40143 B17856.9;42762 B17856.10;42803 B17856.64;43481 B17856.12;46285 B17856.13;47031 B17856.14;47067 B17856.15;47220 B17856.16;44409 B17856.17;46014 B17856.18;46096 B17856.95;47288 B17856.72;46692 B17856.21;47483 B17856.94;47512 B17856.23;47692 B17856.24;46734 B17856.25;47487 B17856.75;47526 B17856.88;47700 B17856.76;47633 B17856.29;47773 B17856.30;47789 B17856.31;47839 B17856.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15663 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1342693) 67108864, degreeTerms% "15663 1;15666 -1;36929 -1;37802 -1;40108 -1;42748 -1;40137 -1;42759 -1;42793 -1;43474 -1;40610 -1;43061 -1;46270 -1;47020 -1;46285 -1;47031 -1;47067 -1;47220 -1;40717 -1;43252 -1;46670 -1;47478 -1;46692 -1;47483 -1;47512 -1;47692 -1;43413 -1;43599 -1;47624 -1;47770 -1;47633 -1;47773 -1;47789 -1;47839 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15666 B17856.0;36929 B17856.33;37802 B17856.34;40108 B17856.35;42748 B17856.36;40137 B17856.5;42759 B17856.6;42793 B17856.7;43474 B17856.8;40610 B17856.37;43061 B17856.38;46270 B17856.39;47020 B17856.40;46285 B17856.13;47031 B17856.14;47067 B17856.15;47220 B17856.16;40717 B17856.41;43252 B17856.42;46670 B17856.43;47478 B17856.73;46692 B17856.21;47483 B17856.94;47512 B17856.23;47692 B17856.24;43413 B17856.45;43599 B17856.46;47624 B17856.47;47770 B17856.48;47633 B17856.29;47773 B17856.30;47789 B17856.31;47839 B17856.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15663 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1383761) 67108864, degreeTerms% "15663 1;15665 -1;36961 -1;37813 -1;40133 -1;42756 -1;40143 -1;42762 -1;42803 -1;43481 -1;40610 -1;43061 -1;46270 -1;47020 -1;46285 -1;47031 -1;47067 -1;47220 -1;40744 -1;43264 -1;46747 -1;47498 -1;46734 -1;47487 -1;47526 -1;47700 -1;43413 -1;43599 -1;47624 -1;47770 -1;47633 -1;47773 -1;47789 -1;47839 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15665 B17856.0;36961 B17856.49;37813 B17856.50;40133 B17856.51;42756 B17856.52;40143 B17856.9;42762 B17856.10;42803 B17856.64;43481 B17856.12;40610 B17856.37;43061 B17856.38;46270 B17856.39;47020 B17856.40;46285 B17856.13;47031 B17856.14;47067 B17856.15;47220 B17856.16;40744 B17856.92;43264 B17856.83;46747 B17856.55;47498 B17856.74;46734 B17856.25;47487 B17856.75;47526 B17856.88;47700 B17856.76;43413 B17856.45;43599 B17856.46;47624 B17856.47;47770 B17856.48;47633 B17856.29;47773 B17856.30;47789 B17856.31;47839 B17856.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15663 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1298835) 67108864, degreeTerms% "15663 1;15664 -1;38042 -1;40540 -1;44425 -1;46019 -1;44409 -1;46014 -1;46096 -1;47288 -1;40717 -1;43252 -1;46670 -1;47478 -1;46692 -1;47483 -1;47512 -1;47692 -1;40744 -1;43264 -1;46747 -1;47498 -1;46734 -1;47487 -1;47526 -1;47700 -1;43413 -1;43599 -1;47624 -1;47770 -1;47633 -1;47773 -1;47789 -1;47839 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15664 B17856.0;38042 B17856.96;40540 B17856.93;44425 B17856.59;46019 B17856.60;44409 B17856.17;46014 B17856.18;46096 B17856.95;47288 B17856.72;40717 B17856.41;43252 B17856.42;46670 B17856.43;47478 B17856.73;46692 B17856.21;47483 B17856.94;47512 B17856.23;47692 B17856.24;40744 B17856.92;43264 B17856.83;46747 B17856.55;47498 B17856.74;46734 B17856.25;47487 B17856.75;47526 B17856.88;47700 B17856.76;43413 B17856.45;43599 B17856.46;47624 B17856.47;47770 B17856.48;47633 B17856.29;47773 B17856.30;47789 B17856.31;47839 B17856.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15670 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-33365) 2097152, degreeTerms% "15670 1;15676 -1;30743 -1;34576 -1;34589 -1;36752 -1;37797 -1;42745 -1;42771 -1;43475 -1;37805 -1;42753 -1;42777 -1;43482 -1;43051 -1;47021 -1;47038 -1;47221 -1;40545 -1;46023 -1;46038 -1;47290 -1;43243 -1;47476 -1;47481 -1;47695 -1;43247 -1;47491 -1;47495 -1;47703 -1;43592 -1;47760 -1;47761 -1;47840 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15676 B17856.0;30743 B17856.61;34576 B17856.62;34589 B17856.2;36752 B17856.4;37797 B17856.34;42745 B17856.36;42771 B17856.6;43475 B17856.8;37805 B17856.50;42753 B17856.52;42777 B17856.10;43482 B17856.12;43051 B17856.38;47021 B17856.40;47038 B17856.14;47221 B17856.16;40545 B17856.58;46023 B17856.60;46038 B17856.18;47290 B17856.72;43243 B17856.42;47476 B17856.44;47481 B17856.22;47695 B17856.24;43247 B17856.54;47491 B17856.56;47495 B17856.26;47703 B17856.76;43592 B17856.46;47760 B17856.48;47761 B17856.30;47840 B17856.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15670 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1087849) 67108864, degreeTerms% "15670 1;15675 -1;31206 -1;34576 -1;34615 -1;36752 -1;40102 -1;42745 -1;42796 -1;43475 -1;40127 -1;42753 -1;42805 -1;43482 -1;46261 -1;47021 -1;47071 -1;47221 -1;44432 -1;46023 -1;46122 -1;47290 -1;46663 -1;47476 -1;47517 -1;47695 -1;46706 -1;47491 -1;47537 -1;47703 -1;47608 -1;47760 -1;47793 -1;47840 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15675 B17856.0;31206 B17856.63;34576 B17856.62;34615 B17856.3;36752 B17856.4;40102 B17856.35;42745 B17856.36;42796 B17856.7;43475 B17856.8;40127 B17856.51;42753 B17856.52;42805 B17856.64;43482 B17856.12;46261 B17856.39;47021 B17856.40;47071 B17856.15;47221 B17856.16;44432 B17856.59;46023 B17856.60;46122 B17856.19;47290 B17856.72;46663 B17856.43;47476 B17856.44;47517 B17856.23;47695 B17856.24;46706 B17856.55;47491 B17856.56;47537 B17856.65;47703 B17856.76;47608 B17856.47;47760 B17856.48;47793 B17856.31;47840 B17856.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15670 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1356017) 67108864, degreeTerms% "15670 1;15674 -1;31242 -1;34589 -1;34615 -1;36752 -1;40165 -1;42771 -1;42796 -1;43475 -1;40177 -1;42777 -1;42805 -1;43482 -1;46300 -1;47038 -1;47071 -1;47221 -1;44470 -1;46038 -1;46122 -1;47290 -1;46690 -1;47481 -1;47517 -1;47695 -1;46713 -1;47495 -1;47537 -1;47703 -1;47609 -1;47761 -1;47793 -1;47840 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15674 B17856.0;31242 B17856.1;34589 B17856.2;34615 B17856.3;36752 B17856.4;40165 B17856.5;42771 B17856.6;42796 B17856.7;43475 B17856.8;40177 B17856.9;42777 B17856.10;42805 B17856.64;43482 B17856.12;46300 B17856.13;47038 B17856.14;47071 B17856.15;47221 B17856.16;44470 B17856.17;46038 B17856.18;46122 B17856.19;47290 B17856.72;46690 B17856.21;47481 B17856.22;47517 B17856.23;47695 B17856.24;46713 B17856.25;47495 B17856.26;47537 B17856.65;47703 B17856.76;47609 B17856.29;47761 B17856.30;47793 B17856.31;47840 B17856.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15670 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1043755) 67108864, degreeTerms% "15670 1;15673 -1;36920 -1;37797 -1;40102 -1;42745 -1;40165 -1;42771 -1;42796 -1;43475 -1;40586 -1;43051 -1;46261 -1;47021 -1;46300 -1;47038 -1;47071 -1;47221 -1;40704 -1;43243 -1;46663 -1;47476 -1;46690 -1;47481 -1;47517 -1;47695 -1;43389 -1;43592 -1;47608 -1;47760 -1;47609 -1;47761 -1;47793 -1;47840 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15673 B17856.0;36920 B17856.33;37797 B17856.34;40102 B17856.35;42745 B17856.36;40165 B17856.5;42771 B17856.6;42796 B17856.7;43475 B17856.8;40586 B17856.37;43051 B17856.38;46261 B17856.39;47021 B17856.40;46300 B17856.13;47038 B17856.14;47071 B17856.15;47221 B17856.16;40704 B17856.41;43243 B17856.42;46663 B17856.43;47476 B17856.44;46690 B17856.21;47481 B17856.22;47517 B17856.23;47695 B17856.24;43389 B17856.45;43592 B17856.46;47608 B17856.47;47760 B17856.48;47609 B17856.29;47761 B17856.30;47793 B17856.31;47840 B17856.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15670 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-933647) 67108864, degreeTerms% "15670 1;15672 -1;36935 -1;37805 -1;40127 -1;42753 -1;40177 -1;42777 -1;42805 -1;43482 -1;40586 -1;43051 -1;46261 -1;47021 -1;46300 -1;47038 -1;47071 -1;47221 -1;40711 -1;43247 -1;46706 -1;47491 -1;46713 -1;47495 -1;47537 -1;47703 -1;43389 -1;43592 -1;47608 -1;47760 -1;47609 -1;47761 -1;47793 -1;47840 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15672 B17856.0;36935 B17856.49;37805 B17856.50;40127 B17856.51;42753 B17856.52;40177 B17856.9;42777 B17856.10;42805 B17856.64;43482 B17856.12;40586 B17856.37;43051 B17856.38;46261 B17856.39;47021 B17856.40;46300 B17856.13;47038 B17856.14;47071 B17856.15;47221 B17856.16;40711 B17856.53;43247 B17856.54;46706 B17856.55;47491 B17856.56;46713 B17856.25;47495 B17856.26;47537 B17856.65;47703 B17856.76;43389 B17856.45;43592 B17856.46;47608 B17856.47;47760 B17856.48;47609 B17856.29;47761 B17856.30;47793 B17856.31;47840 B17856.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15670 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-551621) 33554432, degreeTerms% "15670 1;15671 -1;38060 -1;40545 -1;44432 -1;46023 -1;44470 -1;46038 -1;46122 -1;47290 -1;40704 -1;43243 -1;46663 -1;47476 -1;46690 -1;47481 -1;47517 -1;47695 -1;40711 -1;43247 -1;46706 -1;47491 -1;46713 -1;47495 -1;47537 -1;47703 -1;43389 -1;43592 -1;47608 -1;47760 -1;47609 -1;47761 -1;47793 -1;47840 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15671 B17856.0;38060 B17856.57;40545 B17856.58;44432 B17856.59;46023 B17856.60;44470 B17856.17;46038 B17856.18;46122 B17856.19;47290 B17856.72;40704 B17856.41;43243 B17856.42;46663 B17856.43;47476 B17856.44;46690 B17856.21;47481 B17856.22;47517 B17856.23;47695 B17856.24;40711 B17856.53;43247 B17856.54;46706 B17856.55;47491 B17856.56;46713 B17856.25;47495 B17856.26;47537 B17856.65;47703 B17856.76;43389 B17856.45;43592 B17856.46;47608 B17856.47;47760 B17856.48;47609 B17856.29;47761 B17856.30;47793 B17856.31;47840 B17856.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15677 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-931909) 33554432, degreeTerms% "15677 1;15682 -1;30744 -1;34577 -1;34590 -1;36753 -1;37814 -2;42757 -2;42784 -2;43484 -2;43065 -1;47030 -1;47041 -1;47223 -1;40535 -1;46009 -1;46029 -1;47284 -1;43260 -2;47480 -2;47501 -2;47697 -2;43600 -1;47771 -1;47775 -1;47841 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15682 B17856.0;30744 B17856.61;34577 B17856.62;34590 B17856.2;36753 B17856.4;37814 B17856.34;42757 B17856.36;42784 B17856.6;43484 B17856.8;37814 B17856.50;42757 B17856.52;42784 B17856.10;43484 B17856.12;43065 B17856.38;47030 B17856.40;47041 B17856.14;47223 B17856.16;40535 B17856.58;46009 B17856.60;46029 B17856.18;47284 B17856.20;43260 B17856.42;47480 B17856.73;47501 B17856.94;47697 B17856.24;43260 B17856.54;47480 B17856.74;47501 B17856.75;47697 B17856.28;43600 B17856.46;47771 B17856.77;47775 B17856.30;47841 B17856.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15677 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-983851) 33554432, degreeTerms% "15677 1;15681 -1;31207 -1;34577 -1;34616 -1;36753 -1;40134 -2;42757 -2;42807 -2;43484 -2;46281 -1;47030 -1;47082 -1;47223 -1;44400 -1;46009 -1;46090 -1;47284 -1;46725 -2;47480 -2;47521 -2;47697 -2;47640 -1;47771 -1;47794 -1;47841 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15681 B17856.0;31207 B17856.63;34577 B17856.62;34616 B17856.3;36753 B17856.4;40134 B17856.35;42757 B17856.36;42807 B17856.7;43484 B17856.8;40134 B17856.51;42757 B17856.52;42807 B17856.64;43484 B17856.12;46281 B17856.39;47030 B17856.40;47082 B17856.15;47223 B17856.16;44400 B17856.59;46009 B17856.60;46090 B17856.19;47284 B17856.20;46725 B17856.43;47480 B17856.73;47521 B17856.23;47697 B17856.24;46725 B17856.55;47480 B17856.74;47521 B17856.65;47697 B17856.28;47640 B17856.47;47771 B17856.77;47794 B17856.31;47841 B17856.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15677 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-904495) 33554432, degreeTerms% "15677 1;15680 -1;31243 -1;34590 -1;34616 -1;36753 -1;40199 -2;42784 -2;42807 -2;43484 -2;46331 -1;47041 -1;47082 -1;47223 -1;44448 -1;46029 -1;46090 -1;47284 -1;46765 -2;47501 -2;47521 -2;47697 -2;47647 -1;47775 -1;47794 -1;47841 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15680 B17856.0;31243 B17856.1;34590 B17856.2;34616 B17856.3;36753 B17856.4;40199 B17856.5;42784 B17856.6;42807 B17856.7;43484 B17856.8;40199 B17856.9;42784 B17856.10;42807 B17856.64;43484 B17856.12;46331 B17856.13;47041 B17856.14;47082 B17856.15;47223 B17856.16;44448 B17856.17;46029 B17856.18;46090 B17856.19;47284 B17856.20;46765 B17856.21;47501 B17856.94;47521 B17856.23;47697 B17856.24;46765 B17856.25;47501 B17856.75;47521 B17856.65;47697 B17856.28;47647 B17856.29;47775 B17856.30;47794 B17856.31;47841 B17856.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15677 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1206787) 67108864, degreeTerms% "15677 1;15679 -1;36962 -1;37814 -1;40134 -1;42757 -1;40199 -1;42784 -1;42807 -1;43484 -1;40623 -1;43065 -1;46281 -1;47030 -1;46331 -1;47041 -1;47082 -1;47223 -1;40737 -1;43260 -1;46725 -1;47480 -1;46765 -1;47501 -1;47521 -1;47697 -1;43427 -1;43600 -1;47640 -1;47771 -1;47647 -1;47775 -1;47794 -1;47841 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15679 B17856.68;36962 B17856.33;37814 B17856.34;40134 B17856.35;42757 B17856.36;40199 B17856.5;42784 B17856.6;42807 B17856.7;43484 B17856.8;40623 B17856.37;43065 B17856.38;46281 B17856.39;47030 B17856.40;46331 B17856.13;47041 B17856.14;47082 B17856.15;47223 B17856.16;40737 B17856.41;43260 B17856.42;46725 B17856.43;47480 B17856.73;46765 B17856.21;47501 B17856.94;47521 B17856.23;47697 B17856.24;43427 B17856.45;43600 B17856.46;47640 B17856.47;47771 B17856.77;47647 B17856.29;47775 B17856.30;47794 B17856.31;47841 B17856.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1206787) 67108864, degreeTerms% "15677 1;15679 -1;36962 -1;37814 -1;40134 -1;42757 -1;40199 -1;42784 -1;42807 -1;43484 -1;40623 -1;43065 -1;46281 -1;47030 -1;46331 -1;47041 -1;47082 -1;47223 -1;40737 -1;43260 -1;46725 -1;47480 -1;46765 -1;47501 -1;47521 -1;47697 -1;43427 -1;43600 -1;47640 -1;47771 -1;47647 -1;47775 -1;47794 -1;47841 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15677 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1140503) 67108864, degreeTerms% "15677 1;15678 -1;38034 -1;40535 -1;44400 -1;46009 -1;44448 -1;46029 -1;46090 -1;47284 -1;40737 -2;43260 -2;46725 -2;47480 -2;46765 -2;47501 -2;47521 -2;47697 -2;43427 -1;43600 -1;47640 -1;47771 -1;47647 -1;47775 -1;47794 -1;47841 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15678 B17856.0;38034 B17856.57;40535 B17856.58;44400 B17856.59;46009 B17856.60;44448 B17856.17;46029 B17856.18;46090 B17856.19;47284 B17856.20;40737 B17856.41;43260 B17856.42;46725 B17856.43;47480 B17856.73;46765 B17856.21;47501 B17856.94;47521 B17856.23;47697 B17856.24;40737 B17856.53;43260 B17856.54;46725 B17856.55;47480 B17856.74;46765 B17856.25;47501 B17856.75;47521 B17856.65;47697 B17856.28;43427 B17856.45;43600 B17856.46;47640 B17856.47;47771 B17856.77;47647 B17856.29;47775 B17856.30;47794 B17856.31;47841 B17856.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17904
end
