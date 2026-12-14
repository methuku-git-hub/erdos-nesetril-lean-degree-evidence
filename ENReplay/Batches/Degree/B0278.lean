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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows17664
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655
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
namespace EN.Certificate.ReplayDegreeRows.Rows17792

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15546 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1700511) 67108864, degreeTerms% "15546 1;15548 -1;36949 -1;37772 -1;40120 -1;42678 -1;40129 -1;42699 -1;42792 -1;43445 -1;40608 -1;43041 -1;46276 -1;46968 -1;46268 -1;46976 -1;47053 -1;47200 -1;40755 -1;43234 -1;46743 -1;47446 -1;46749 -1;47455 -1;47514 -1;47663 -1;43416 -1;43588 -1;47637 -1;47748 -1;47628 -1;47754 -1;47781 -1;47816 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15548 B17664.94;36949 B17664.165;37772 B17664.103;40120 B17664.131;42678 B17664.104;40129 B17664.145;42699 B17664.105;42792 B17664.132;43445 B17664.106;40608 B17664.169;43041 B17664.107;46276 B17664.133;46968 B17664.108;46268 B17664.146;46976 B17664.109;47053 B17664.134;47200 B17664.110;40755 B17664.157;43234 B17664.119;46743 B17664.139;47446 B17664.120;46749 B17664.149;47455 B17664.121;47514 B17664.140;47663 B17664.162;43416 B17664.171;43588 B17664.123;47637 B17664.166;47748 B17664.124;47628 B17664.167;47754 B17664.125;47781 B17664.142;47816 B17664.126"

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
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15546 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2046541) 67108864, degreeTerms% "15546 1;15547 -1;38058 -1;40529 -1;44419 -1;45966 -1;44427 -1;45983 -1;46106 -1;47274 -1;40721 -1;43228 -1;46693 -1;47442 -1;46672 -1;47452 -1;47511 -1;47662 -1;40755 -1;43234 -1;46743 -1;47446 -1;46749 -1;47455 -1;47514 -1;47663 -1;43416 -1;43588 -1;47637 -1;47748 -1;47628 -1;47754 -1;47781 -1;47816 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15547 B17664.94;38058 B17664.156;40529 B17664.111;44419 B17664.135;45966 B17664.112;44427 B17664.147;45983 B17664.113;46106 B17664.136;47274 B17664.160;40721 B17664.170;43228 B17664.115;46693 B17664.137;47442 B17664.116;46672 B17664.148;47452 B17664.117;47511 B17664.138;47662 B17664.118;40755 B17664.157;43234 B17664.119;46743 B17664.139;47446 B17664.120;46749 B17664.149;47455 B17664.121;47514 B17664.140;47663 B17664.162;43416 B17664.171;43588 B17664.123;47637 B17664.166;47748 B17664.124;47628 B17664.167;47754 B17664.125;47781 B17664.142;47816 B17664.126"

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
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15553 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-259403) 16777216, degreeTerms% "15553 1;15558 -1;30718 -1;34530 -1;34537 -1;36731 -1;37773 -2;42679 -2;42700 -2;43446 -2;43044 -1;46969 -1;46978 -1;47201 -1;40525 -1;45964 -1;45982 -1;47274 -1;43231 -2;47445 -2;47453 -2;47663 -2;43590 -1;47749 -1;47755 -1;47817 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15558 B17664.94;30718 B17664.95;34530 B17664.96;34537 B17664.97;36731 B17664.98;37773 B17664.99;42679 B17664.100;42700 B17664.101;43446 B17664.102;37773 B17664.103;42679 B17664.104;42700 B17664.105;43446 B17664.106;43044 B17664.107;46969 B17664.108;46978 B17664.109;47201 B17664.110;40525 B17664.111;45964 B17664.112;45982 B17664.113;47274 B17664.114;43231 B17664.115;47445 B17664.116;47453 B17664.117;47663 B17664.118;43231 B17664.119;47445 B17664.120;47453 B17664.121;47663 B17664.122;43590 B17664.123;47749 B17664.124;47755 B17664.125;47817 B17664.126"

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
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15553 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-322739) 33554432, degreeTerms% "15553 1;15557 -1;31193 -1;34530 -1;34599 -1;36731 -1;40121 -2;42679 -2;42794 -2;43446 -2;46280 -1;46969 -1;47055 -1;47201 -1;44415 -1;45964 -1;46095 -1;47274 -1;46739 -2;47445 -2;47513 -2;47663 -2;47649 -1;47749 -1;47782 -1;47817 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15557 B17664.94;31193 B17664.127;34530 B17664.96;34599 B17664.128;36731 B17664.98;40121 B17664.129;42679 B17664.100;42794 B17664.130;43446 B17664.102;40121 B17664.131;42679 B17664.104;42794 B17664.132;43446 B17664.106;46280 B17664.133;46969 B17664.108;47055 B17664.134;47201 B17664.110;44415 B17664.135;45964 B17664.112;46095 B17664.172;47274 B17664.114;46739 B17664.137;47445 B17664.116;47513 B17664.138;47663 B17664.118;46739 B17664.139;47445 B17664.120;47513 B17664.140;47663 B17664.122;47649 B17664.166;47749 B17664.124;47782 B17664.142;47817 B17664.126"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15553 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-80195) 4194304, degreeTerms% "15553 1;15556 -1;31209 -1;34537 -1;34599 -1;36731 -1;40140 -2;42700 -2;42794 -2;43446 -2;46287 -1;46978 -1;47055 -1;47201 -1;44407 -1;45982 -1;46095 -1;47274 -1;46732 -2;47453 -2;47513 -2;47663 -2;47646 -1;47755 -1;47782 -1;47817 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15556 B17664.94;31209 B17664.143;34537 B17664.97;34599 B17664.128;36731 B17664.98;40140 B17664.144;42700 B17664.101;42794 B17664.130;43446 B17664.102;40140 B17664.145;42700 B17664.105;42794 B17664.132;43446 B17664.106;46287 B17664.146;46978 B17664.109;47055 B17664.134;47201 B17664.110;44407 B17664.147;45982 B17664.113;46095 B17664.172;47274 B17664.114;46732 B17664.148;47453 B17664.117;47513 B17664.138;47663 B17664.118;46732 B17664.149;47453 B17664.121;47513 B17664.140;47663 B17664.122;47646 B17664.167;47755 B17664.125;47782 B17664.142;47817 B17664.126"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15553 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-25871) 1048576, degreeTerms% "15553 1;15555 -1;36950 -1;37773 -1;40121 -1;42679 -1;40140 -1;42700 -1;42794 -1;43446 -1;40622 -1;43044 -1;46280 -1;46969 -1;46287 -1;46978 -1;47055 -1;47201 -1;40742 -1;43231 -1;46739 -1;47445 -1;46732 -1;47453 -1;47513 -1;47663 -1;43431 -1;43590 -1;47649 -1;47749 -1;47646 -1;47755 -1;47782 -1;47817 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15555 B17664.151;36950 B17664.152;37773 B17664.99;40121 B17664.129;42679 B17664.100;40140 B17664.144;42700 B17664.101;42794 B17664.130;43446 B17664.102;40622 B17664.153;43044 B17664.107;46280 B17664.133;46969 B17664.108;46287 B17664.146;46978 B17664.109;47055 B17664.134;47201 B17664.110;40742 B17664.170;43231 B17664.115;46739 B17664.137;47445 B17664.116;46732 B17664.148;47453 B17664.117;47513 B17664.138;47663 B17664.118;43431 B17664.171;43590 B17664.123;47649 B17664.166;47749 B17664.124;47646 B17664.167;47755 B17664.125;47782 B17664.142;47817 B17664.126"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-25871) 1048576, degreeTerms% "15553 1;15555 -1;36950 -1;37773 -1;40121 -1;42679 -1;40140 -1;42700 -1;42794 -1;43446 -1;40622 -1;43044 -1;46280 -1;46969 -1;46287 -1;46978 -1;47055 -1;47201 -1;40742 -1;43231 -1;46739 -1;47445 -1;46732 -1;47453 -1;47513 -1;47663 -1;43431 -1;43590 -1;47649 -1;47749 -1;47646 -1;47755 -1;47782 -1;47817 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15553 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1844873) 67108864, degreeTerms% "15553 1;15554 -1;38039 -1;40525 -1;44415 -1;45964 -1;44407 -1;45982 -1;46095 -1;47274 -1;40742 -2;43231 -2;46739 -2;47445 -2;46732 -2;47453 -2;47513 -2;47663 -2;43431 -1;43590 -1;47649 -1;47749 -1;47646 -1;47755 -1;47782 -1;47817 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15554 B17664.94;38039 B17664.173;40525 B17664.111;44415 B17664.135;45964 B17664.112;44407 B17664.147;45982 B17664.113;46095 B17664.172;47274 B17664.114;40742 B17664.170;43231 B17664.115;46739 B17664.137;47445 B17664.116;46732 B17664.148;47453 B17664.117;47513 B17664.138;47663 B17664.118;40742 B17664.174;43231 B17664.119;46739 B17664.139;47445 B17664.120;46732 B17664.149;47453 B17664.121;47513 B17664.140;47663 B17664.122;43431 B17664.171;43590 B17664.123;47649 B17664.166;47749 B17664.124;47646 B17664.167;47755 B17664.125;47782 B17664.142;47817 B17664.126"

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
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15559 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-780229) 33554432, degreeTerms% "15559 1;15564 -1;30719 -1;34531 -1;34541 -1;36732 -1;37768 -2;42676 -2;42703 -2;43447 -2;43039 -1;46970 -1;46981 -1;47202 -1;40527 -1;45967 -1;45988 -1;47275 -1;43226 -2;47444 -2;47458 -2;47665 -2;43586 -1;47750 -1;47758 -1;47818 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15564 B17664.94;30719 B17664.95;34531 B17664.96;34541 B17664.97;36732 B17664.98;37768 B17664.99;42676 B17664.100;42703 B17664.101;43447 B17664.102;37768 B17664.103;42676 B17664.104;42703 B17664.105;43447 B17664.106;43039 B17664.107;46970 B17664.108;46981 B17664.109;47202 B17664.110;40527 B17664.111;45967 B17664.112;45988 B17664.113;47275 B17664.160;43226 B17664.115;47444 B17664.116;47458 B17664.117;47665 B17664.118;43226 B17664.119;47444 B17664.120;47458 B17664.121;47665 B17664.122;43586 B17664.123;47750 B17664.124;47758 B17664.125;47818 B17664.126"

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
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15559 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-981955) 67108864, degreeTerms% "15559 1;15563 -1;31194 -1;34531 -1;34603 -1;36732 -1;40115 -2;42676 -2;42798 -2;43447 -2;46274 -1;46970 -1;47058 -1;47202 -1;44420 -1;45967 -1;46111 -1;47275 -1;46705 -2;47444 -2;47519 -2;47665 -2;47612 -1;47750 -1;47783 -1;47818 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15563 B17664.94;31194 B17664.127;34531 B17664.96;34603 B17664.128;36732 B17664.98;40115 B17664.129;42676 B17664.100;42798 B17664.130;43447 B17664.102;40115 B17664.131;42676 B17664.104;42798 B17664.132;43447 B17664.106;46274 B17664.133;46970 B17664.108;47058 B17664.134;47202 B17664.110;44420 B17664.135;45967 B17664.112;46111 B17664.136;47275 B17664.160;46705 B17664.137;47444 B17664.116;47519 B17664.138;47665 B17664.118;46705 B17664.139;47444 B17664.120;47519 B17664.140;47665 B17664.122;47612 B17664.141;47750 B17664.124;47783 B17664.142;47818 B17664.126"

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
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15559 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2030601) 67108864, degreeTerms% "15559 1;15562 -1;31227 -1;34541 -1;34603 -1;36732 -1;40174 -2;42703 -2;42798 -2;43447 -2;46302 -1;46981 -1;47058 -1;47202 -1;44462 -1;45988 -1;46111 -1;47275 -1;46711 -2;47458 -2;47519 -2;47665 -2;47613 -1;47758 -1;47783 -1;47818 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15562 B17664.94;31227 B17664.143;34541 B17664.97;34603 B17664.128;36732 B17664.98;40174 B17664.144;42703 B17664.101;42798 B17664.130;43447 B17664.102;40174 B17664.145;42703 B17664.105;42798 B17664.132;43447 B17664.106;46302 B17664.146;46981 B17664.109;47058 B17664.134;47202 B17664.110;44462 B17664.147;45988 B17664.113;46111 B17664.136;47275 B17664.160;46711 B17664.148;47458 B17664.117;47519 B17664.138;47665 B17664.118;46711 B17664.149;47458 B17664.121;47519 B17664.140;47665 B17664.122;47613 B17664.150;47758 B17664.125;47783 B17664.142;47818 B17664.126"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15559 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-306371) 16777216, degreeTerms% "15559 1;15561 -1;36932 -1;37768 -1;40115 -1;42676 -1;40174 -1;42703 -1;42798 -1;43447 -1;40589 -1;43039 -1;46274 -1;46970 -1;46302 -1;46981 -1;47058 -1;47202 -1;40710 -1;43226 -1;46705 -1;47444 -1;46711 -1;47458 -1;47519 -1;47665 -1;43394 -1;43586 -1;47612 -1;47750 -1;47613 -1;47758 -1;47783 -1;47818 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15561 B17664.151;36932 B17664.152;37768 B17664.99;40115 B17664.129;42676 B17664.100;40174 B17664.144;42703 B17664.101;42798 B17664.130;43447 B17664.102;40589 B17664.153;43039 B17664.107;46274 B17664.133;46970 B17664.108;46302 B17664.146;46981 B17664.109;47058 B17664.134;47202 B17664.110;40710 B17664.154;43226 B17664.115;46705 B17664.137;47444 B17664.116;46711 B17664.148;47458 B17664.117;47519 B17664.138;47665 B17664.118;43394 B17664.155;43586 B17664.123;47612 B17664.141;47750 B17664.124;47613 B17664.150;47758 B17664.125;47783 B17664.142;47818 B17664.126"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-306371) 16777216, degreeTerms% "15559 1;15561 -1;36932 -1;37768 -1;40115 -1;42676 -1;40174 -1;42703 -1;42798 -1;43447 -1;40589 -1;43039 -1;46274 -1;46970 -1;46302 -1;46981 -1;47058 -1;47202 -1;40710 -1;43226 -1;46705 -1;47444 -1;46711 -1;47458 -1;47519 -1;47665 -1;43394 -1;43586 -1;47612 -1;47750 -1;47613 -1;47758 -1;47783 -1;47818 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15559 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-505941) 33554432, degreeTerms% "15559 1;15560 -1;38056 -1;40527 -1;44420 -1;45967 -1;44462 -1;45988 -1;46111 -1;47275 -1;40710 -2;43226 -2;46705 -2;47444 -2;46711 -2;47458 -2;47519 -2;47665 -2;43394 -1;43586 -1;47612 -1;47750 -1;47613 -1;47758 -1;47783 -1;47818 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15560 B17664.94;38056 B17664.156;40527 B17664.111;44420 B17664.135;45967 B17664.112;44462 B17664.147;45988 B17664.113;46111 B17664.136;47275 B17664.160;40710 B17664.154;43226 B17664.115;46705 B17664.137;47444 B17664.116;46711 B17664.148;47458 B17664.117;47519 B17664.138;47665 B17664.118;40710 B17664.157;43226 B17664.119;46705 B17664.139;47444 B17664.120;46711 B17664.149;47458 B17664.121;47519 B17664.140;47665 B17664.122;43394 B17664.155;43586 B17664.123;47612 B17664.141;47750 B17664.124;47613 B17664.150;47758 B17664.125;47783 B17664.142;47818 B17664.126"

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
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15565 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2273001) 67108864, degreeTerms% "15565 1;15570 -1;30720 -1;34542 -2;36733 -1;37751 -1;42680 -2;43448 -1;37774 -1;42707 -2;43455 -1;43018 -1;46983 -2;47203 -1;40512 -1;45989 -2;47276 -1;43193 -1;47432 -2;47666 -1;43214 -1;47462 -2;47677 -1;43571 -1;47738 -2;47819 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15570 B17664.94;30720 B17664.95;34542 B17664.96;34542 B17664.97;36733 B17664.98;37751 B17664.99;42680 B17664.100;42680 B17664.101;43448 B17664.102;37774 B17664.103;42707 B17664.104;42707 B17664.105;43455 B17664.106;43018 B17664.107;46983 B17664.108;46983 B17664.109;47203 B17664.110;40512 B17664.111;45989 B17664.112;45989 B17664.113;47276 B17664.160;43193 B17664.115;47432 B17664.175;47432 B17664.161;47666 B17664.118;43214 B17664.119;47462 B17664.176;47462 B17664.177;47677 B17664.162;43571 B17664.123;47738 B17664.163;47738 B17664.164;47819 B17664.126"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15565 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-780961) 33554432, degreeTerms% "15565 1;15569 -1;31228 -1;34542 -1;34628 -1;36733 -1;40155 -1;42680 -1;42816 -1;43448 -1;40190 -1;42707 -1;42819 -1;43455 -1;46305 -1;46983 -1;47088 -1;47203 -1;44463 -1;45989 -1;46136 -1;47276 -1;46675 -1;47432 -1;47539 -1;47666 -1;46777 -1;47462 -1;47548 -1;47677 -1;47614 -1;47738 -1;47784 -1;47819 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15569 B17664.158;31228 B17664.127;34542 B17664.96;34628 B17664.128;36733 B17664.98;40155 B17664.129;42680 B17664.100;42816 B17664.130;43448 B17664.102;40190 B17664.131;42707 B17664.104;42819 B17664.132;43455 B17664.106;46305 B17664.133;46983 B17664.108;47088 B17664.134;47203 B17664.110;44463 B17664.135;45989 B17664.112;46136 B17664.136;47276 B17664.160;46675 B17664.137;47432 B17664.175;47539 B17664.138;47666 B17664.118;46777 B17664.139;47462 B17664.176;47548 B17664.140;47677 B17664.162;47614 B17664.141;47738 B17664.163;47784 B17664.159;47819 B17664.126"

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

end EN.Certificate.ReplayDegreeRows.Rows17792
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17808

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15565 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-780961) 33554432, degreeTerms% "15565 1;15569 -1;31228 -1;34542 -1;34628 -1;36733 -1;40155 -1;42680 -1;42816 -1;43448 -1;40190 -1;42707 -1;42819 -1;43455 -1;46305 -1;46983 -1;47088 -1;47203 -1;44463 -1;45989 -1;46136 -1;47276 -1;46675 -1;47432 -1;47539 -1;47666 -1;46777 -1;47462 -1;47548 -1;47677 -1;47614 -1;47738 -1;47784 -1;47819 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15569 B17664.158;31228 B17664.127;34542 B17664.96;34628 B17664.128;36733 B17664.98;40155 B17664.129;42680 B17664.100;42816 B17664.130;43448 B17664.102;40190 B17664.131;42707 B17664.104;42819 B17664.132;43455 B17664.106;46305 B17664.133;46983 B17664.108;47088 B17664.134;47203 B17664.110;44463 B17664.135;45989 B17664.112;46136 B17664.136;47276 B17664.160;46675 B17664.137;47432 B17664.175;47539 B17664.138;47666 B17664.118;46777 B17664.139;47462 B17664.176;47548 B17664.140;47677 B17664.162;47614 B17664.141;47738 B17664.163;47784 B17664.159;47819 B17664.126"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15565 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1727239) 67108864, degreeTerms% "15565 1;15568 -1;36909 -1;37751 -1;40155 -2;42680 -2;42816 -1;43448 -1;40591 -1;43018 -1;46305 -2;46983 -2;47088 -1;47203 -1;40693 -1;43193 -1;46675 -2;47432 -2;47539 -1;47666 -1;43395 -1;43571 -1;47614 -2;47738 -2;47784 -1;47819 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15568 B17664.94;36909 B17664.152;37751 B17664.99;40155 B17664.129;42680 B17664.100;40155 B17664.144;42680 B17664.101;42816 B17664.130;43448 B17664.102;40591 B17664.153;43018 B17664.107;46305 B17664.133;46983 B17664.108;46305 B17664.146;46983 B17664.109;47088 B17664.134;47203 B17664.110;40693 B17664.154;43193 B17664.115;46675 B17664.137;47432 B17664.175;46675 B17664.148;47432 B17664.161;47539 B17664.138;47666 B17664.118;43395 B17664.155;43571 B17664.123;47614 B17664.141;47738 B17664.163;47614 B17664.150;47738 B17664.164;47784 B17664.159;47819 B17664.126"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15565 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-838785) 33554432, degreeTerms% "15565 1;15567 -1;36951 -1;37774 -1;40190 -2;42707 -2;42819 -1;43455 -1;40591 -1;43018 -1;46305 -2;46983 -2;47088 -1;47203 -1;40749 -1;43214 -1;46777 -2;47462 -2;47548 -1;47677 -1;43395 -1;43571 -1;47614 -2;47738 -2;47784 -1;47819 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15567 B17664.94;36951 B17664.165;37774 B17664.103;40190 B17664.131;42707 B17664.104;40190 B17664.145;42707 B17664.105;42819 B17664.132;43455 B17664.106;40591 B17664.153;43018 B17664.107;46305 B17664.133;46983 B17664.108;46305 B17664.146;46983 B17664.109;47088 B17664.134;47203 B17664.110;40749 B17664.157;43214 B17664.119;46777 B17664.139;47462 B17664.176;46777 B17664.149;47462 B17664.177;47548 B17664.140;47677 B17664.162;43395 B17664.155;43571 B17664.123;47614 B17664.141;47738 B17664.163;47614 B17664.150;47738 B17664.164;47784 B17664.159;47819 B17664.126"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15565 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1609617) 67108864, degreeTerms% "15565 1;15566 -1;38048 -1;40512 -1;44463 -2;45989 -2;46136 -1;47276 -1;40693 -1;43193 -1;46675 -2;47432 -2;47539 -1;47666 -1;40749 -1;43214 -1;46777 -2;47462 -2;47548 -1;47677 -1;43395 -1;43571 -1;47614 -2;47738 -2;47784 -1;47819 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15566 B17664.94;38048 B17664.156;40512 B17664.111;44463 B17664.135;45989 B17664.112;44463 B17664.147;45989 B17664.113;46136 B17664.136;47276 B17664.160;40693 B17664.154;43193 B17664.115;46675 B17664.137;47432 B17664.175;46675 B17664.148;47432 B17664.161;47539 B17664.138;47666 B17664.118;40749 B17664.157;43214 B17664.119;46777 B17664.139;47462 B17664.176;46777 B17664.149;47462 B17664.177;47548 B17664.140;47677 B17664.162;43395 B17664.155;43571 B17664.123;47614 B17664.141;47738 B17664.163;47614 B17664.150;47738 B17664.164;47784 B17664.159;47819 B17664.126"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15571 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1889303) 67108864, degreeTerms% "15571 1;15575 -1;30721 -1;34543 -2;36734 -1;37753 -2;42682 -4;43449 -2;43019 -1;46984 -2;47204 -1;40513 -1;45990 -2;47278 -1;43195 -2;47436 -4;47669 -2;43572 -1;47739 -2;47820 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15575 B17664.94;30721 B17664.95;34543 B17664.96;34543 B17664.97;36734 B17664.98;37753 B17664.99;42682 B17664.100;42682 B17664.101;43449 B17664.102;37753 B17664.103;42682 B17664.104;42682 B17664.105;43449 B17664.106;43019 B17664.107;46984 B17664.108;46984 B17664.109;47204 B17664.110;40513 B17664.111;45990 B17664.112;45990 B17664.113;47278 B17664.160;43195 B17664.115;47436 B17664.175;47436 B17664.161;47669 B17664.118;43195 B17664.119;47436 B17664.176;47436 B17664.177;47669 B17664.122;43572 B17664.123;47739 B17664.163;47739 B17664.164;47820 B17664.126"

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
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15571 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1734149) 67108864, degreeTerms% "15571 1;15574 -1;31229 -1;34543 -1;34629 -1;36734 -1;40160 -2;42682 -2;42817 -2;43449 -2;46308 -1;46984 -1;47089 -1;47204 -1;44464 -1;45990 -1;46137 -1;47278 -1;46687 -2;47436 -2;47541 -2;47669 -2;47618 -1;47739 -1;47785 -1;47820 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15574 B17664.158;31229 B17664.127;34543 B17664.96;34629 B17664.128;36734 B17664.98;40160 B17664.129;42682 B17664.100;42817 B17664.130;43449 B17664.102;40160 B17664.131;42682 B17664.104;42817 B17664.132;43449 B17664.106;46308 B17664.133;46984 B17664.108;47089 B17664.134;47204 B17664.110;44464 B17664.135;45990 B17664.112;46137 B17664.136;47278 B17664.160;46687 B17664.137;47436 B17664.175;47541 B17664.138;47669 B17664.118;46687 B17664.139;47436 B17664.176;47541 B17664.140;47669 B17664.122;47618 B17664.141;47739 B17664.163;47785 B17664.159;47820 B17664.126"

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

noncomputable def row6 : WeightedRow := ⟨mkRat (-1734149) 67108864, degreeTerms% "15571 1;15574 -1;31229 -1;34543 -1;34629 -1;36734 -1;40160 -2;42682 -2;42817 -2;43449 -2;46308 -1;46984 -1;47089 -1;47204 -1;44464 -1;45990 -1;46137 -1;47278 -1;46687 -2;47436 -2;47541 -2;47669 -2;47618 -1;47739 -1;47785 -1;47820 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15571 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1425299) 67108864, degreeTerms% "15571 1;15573 -1;36914 -1;37753 -1;40160 -2;42682 -2;42817 -1;43449 -1;40594 -1;43019 -1;46308 -2;46984 -2;47089 -1;47204 -1;40700 -1;43195 -1;46687 -2;47436 -2;47541 -1;47669 -1;43398 -1;43572 -1;47618 -2;47739 -2;47785 -1;47820 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15573 B17664.151;36914 B17664.152;37753 B17664.99;40160 B17664.129;42682 B17664.100;40160 B17664.144;42682 B17664.101;42817 B17664.130;43449 B17664.102;40594 B17664.153;43019 B17664.107;46308 B17664.133;46984 B17664.108;46308 B17664.146;46984 B17664.109;47089 B17664.134;47204 B17664.110;40700 B17664.154;43195 B17664.115;46687 B17664.137;47436 B17664.175;46687 B17664.148;47436 B17664.161;47541 B17664.138;47669 B17664.118;43398 B17664.155;43572 B17664.123;47618 B17664.141;47739 B17664.163;47618 B17664.150;47739 B17664.164;47785 B17664.159;47820 B17664.126"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1425299) 67108864, degreeTerms% "15571 1;15573 -1;36914 -1;37753 -1;40160 -2;42682 -2;42817 -1;43449 -1;40594 -1;43019 -1;46308 -2;46984 -2;47089 -1;47204 -1;40700 -1;43195 -1;46687 -2;47436 -2;47541 -1;47669 -1;43398 -1;43572 -1;47618 -2;47739 -2;47785 -1;47820 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15571 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1369485) 67108864, degreeTerms% "15571 1;15572 -1;38049 -1;40513 -1;44464 -2;45990 -2;46137 -1;47278 -1;40700 -2;43195 -2;46687 -4;47436 -4;47541 -2;47669 -2;43398 -1;43572 -1;47618 -2;47739 -2;47785 -1;47820 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15572 B17664.94;38049 B17664.156;40513 B17664.111;44464 B17664.135;45990 B17664.112;44464 B17664.147;45990 B17664.113;46137 B17664.136;47278 B17664.160;40700 B17664.154;43195 B17664.115;46687 B17664.137;47436 B17664.175;46687 B17664.148;47436 B17664.161;47541 B17664.138;47669 B17664.118;40700 B17664.157;43195 B17664.119;46687 B17664.139;47436 B17664.176;46687 B17664.149;47436 B17664.177;47541 B17664.140;47669 B17664.122;43398 B17664.155;43572 B17664.123;47618 B17664.141;47739 B17664.163;47618 B17664.150;47739 B17664.164;47785 B17664.159;47820 B17664.126"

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
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15576 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-489775) 33554432, degreeTerms% "15576 1;15581 -1;30722 -1;34544 -2;36735 -1;37754 -1;42683 -2;43450 -1;37775 -1;42708 -2;43457 -1;43020 -1;46986 -2;47205 -1;40505 -1;45970 -2;47277 -1;43194 -1;47434 -2;47668 -1;43205 -1;47450 -2;47678 -1;43573 -1;47740 -2;47821 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15581 B17664.94;30722 B17664.95;34544 B17664.96;34544 B17664.97;36735 B17664.98;37754 B17664.99;42683 B17664.100;42683 B17664.101;43450 B17664.102;37775 B17664.103;42708 B17664.104;42708 B17664.105;43457 B17664.106;43020 B17664.107;46986 B17664.108;46986 B17664.109;47205 B17664.110;40505 B17664.111;45970 B17664.112;45970 B17664.113;47277 B17664.114;43194 B17664.115;47434 B17664.175;47434 B17664.161;47668 B17664.118;43205 B17664.119;47450 B17664.176;47450 B17664.177;47678 B17664.122;43573 B17664.123;47740 B17664.163;47740 B17664.164;47821 B17664.126"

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
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15576 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-307205) 16777216, degreeTerms% "15576 1;15580 -1;31230 -1;34544 -1;34630 -1;36735 -1;40161 -1;42683 -1;42818 -1;43450 -1;40191 -1;42708 -1;42820 -1;43457 -1;46312 -1;46986 -1;47090 -1;47205 -1;44445 -1;45970 -1;46131 -1;47277 -1;46683 -1;47434 -1;47540 -1;47668 -1;46763 -1;47450 -1;47544 -1;47678 -1;47622 -1;47740 -1;47786 -1;47821 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15580 B17664.158;31230 B17664.127;34544 B17664.96;34630 B17664.128;36735 B17664.98;40161 B17664.129;42683 B17664.100;42818 B17664.130;43450 B17664.102;40191 B17664.131;42708 B17664.104;42820 B17664.132;43457 B17664.106;46312 B17664.133;46986 B17664.108;47090 B17664.134;47205 B17664.110;44445 B17664.135;45970 B17664.112;46131 B17664.136;47277 B17664.114;46683 B17664.137;47434 B17664.175;47540 B17664.138;47668 B17664.118;46763 B17664.139;47450 B17664.176;47544 B17664.140;47678 B17664.122;47622 B17664.141;47740 B17664.163;47786 B17664.159;47821 B17664.126"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-307205) 16777216, degreeTerms% "15576 1;15580 -1;31230 -1;34544 -1;34630 -1;36735 -1;40161 -1;42683 -1;42818 -1;43450 -1;40191 -1;42708 -1;42820 -1;43457 -1;46312 -1;46986 -1;47090 -1;47205 -1;44445 -1;45970 -1;46131 -1;47277 -1;46683 -1;47434 -1;47540 -1;47668 -1;46763 -1;47450 -1;47544 -1;47678 -1;47622 -1;47740 -1;47786 -1;47821 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15576 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-403695) 33554432, degreeTerms% "15576 1;15579 -1;36915 -1;37754 -1;40161 -2;42683 -2;42818 -1;43450 -1;40597 -1;43020 -1;46312 -2;46986 -2;47090 -1;47205 -1;40697 -1;43194 -1;46683 -2;47434 -2;47540 -1;47668 -1;43401 -1;43573 -1;47622 -2;47740 -2;47786 -1;47821 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15579 B17664.94;36915 B17664.152;37754 B17664.99;40161 B17664.129;42683 B17664.100;40161 B17664.144;42683 B17664.101;42818 B17664.130;43450 B17664.102;40597 B17664.153;43020 B17664.107;46312 B17664.133;46986 B17664.108;46312 B17664.146;46986 B17664.109;47090 B17664.134;47205 B17664.110;40697 B17664.154;43194 B17664.115;46683 B17664.137;47434 B17664.175;46683 B17664.148;47434 B17664.161;47540 B17664.138;47668 B17664.118;43401 B17664.155;43573 B17664.123;47622 B17664.141;47740 B17664.163;47622 B17664.150;47740 B17664.164;47786 B17664.159;47821 B17664.126"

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

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15576 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-417221) 33554432, degreeTerms% "15576 1;15578 -1;36952 -1;37775 -1;40191 -2;42708 -2;42820 -1;43457 -1;40597 -1;43020 -1;46312 -2;46986 -2;47090 -1;47205 -1;40734 -1;43205 -1;46763 -2;47450 -2;47544 -1;47678 -1;43401 -1;43573 -1;47622 -2;47740 -2;47786 -1;47821 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15578 B17664.94;36952 B17664.165;37775 B17664.103;40191 B17664.131;42708 B17664.104;40191 B17664.145;42708 B17664.105;42820 B17664.132;43457 B17664.106;40597 B17664.153;43020 B17664.107;46312 B17664.133;46986 B17664.108;46312 B17664.146;46986 B17664.109;47090 B17664.134;47205 B17664.110;40734 B17664.157;43205 B17664.119;46763 B17664.139;47450 B17664.176;46763 B17664.149;47450 B17664.177;47544 B17664.140;47678 B17664.122;43401 B17664.155;43573 B17664.123;47622 B17664.141;47740 B17664.163;47622 B17664.150;47740 B17664.164;47786 B17664.159;47821 B17664.126"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15576 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-966371) 67108864, degreeTerms% "15576 1;15577 -1;38030 -1;40505 -1;44445 -2;45970 -2;46131 -1;47277 -1;40697 -1;43194 -1;46683 -2;47434 -2;47540 -1;47668 -1;40734 -1;43205 -1;46763 -2;47450 -2;47544 -1;47678 -1;43401 -1;43573 -1;47622 -2;47740 -2;47786 -1;47821 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15577 B17664.94;38030 B17664.156;40505 B17664.111;44445 B17664.135;45970 B17664.112;44445 B17664.147;45970 B17664.113;46131 B17664.136;47277 B17664.114;40697 B17664.154;43194 B17664.115;46683 B17664.137;47434 B17664.175;46683 B17664.148;47434 B17664.161;47540 B17664.138;47668 B17664.118;40734 B17664.157;43205 B17664.119;46763 B17664.139;47450 B17664.176;46763 B17664.149;47450 B17664.177;47544 B17664.140;47678 B17664.122;43401 B17664.155;43573 B17664.123;47622 B17664.141;47740 B17664.163;47622 B17664.150;47740 B17664.164;47786 B17664.159;47821 B17664.126"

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

end EN.Certificate.ReplayDegreeRows.Rows17808
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17824

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15582 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1171849) 33554432, degreeTerms% "15582 1;15588 -1;30724 -1;34546 -1;34550 -1;36736 -1;37756 -1;42685 -1;42689 -1;43451 -1;37780 -1;42711 -1;42717 -1;43459 -1;43024 -1;46987 -1;46991 -1;47206 -1;40519 -1;45993 -1;45998 -1;47279 -1;43199 -1;47438 -1;47439 -1;47670 -1;43222 -1;47469 -1;47473 -1;47681 -1;43576 -1;47744 -1;47745 -1;47825 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15588 B17664.94;30724 B17664.95;34546 B17664.96;34550 B17664.97;36736 B17664.98;37756 B17664.99;42685 B17664.100;42689 B17664.101;43451 B17664.102;37780 B17664.103;42711 B17664.104;42717 B17664.105;43459 B17664.106;43024 B17664.107;46987 B17664.108;46991 B17664.109;47206 B17664.110;40519 B17664.111;45993 B17664.112;45998 B17664.113;47279 B17664.160;43199 B17664.115;47438 B17664.175;47439 B17664.161;47670 B17664.118;43222 B17664.119;47469 B17664.176;47473 B17664.177;47681 B17664.162;43576 B17664.123;47744 B17664.163;47745 B17664.164;47825 B17664.126"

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
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15582 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1050967) 33554432, degreeTerms% "15582 1;15587 -1;31200 -1;34546 -1;34612 -1;36736 -1;40100 -1;42685 -1;42795 -1;43451 -1;40130 -1;42711 -1;42805 -1;43459 -1;46262 -1;46987 -1;47068 -1;47206 -1;44428 -1;45993 -1;46120 -1;47279 -1;46661 -1;47438 -1;47515 -1;47670 -1;46750 -1;47469 -1;47537 -1;47681 -1;47615 -1;47744 -1;47790 -1;47825 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15587 B17664.94;31200 B17664.127;34546 B17664.96;34612 B17664.128;36736 B17664.98;40100 B17664.129;42685 B17664.100;42795 B17664.178;43451 B17664.102;40130 B17664.131;42711 B17664.104;42805 B17664.132;43459 B17664.106;46262 B17664.133;46987 B17664.108;47068 B17664.134;47206 B17664.110;44428 B17664.135;45993 B17664.112;46120 B17664.136;47279 B17664.160;46661 B17664.137;47438 B17664.175;47515 B17664.179;47670 B17664.118;46750 B17664.139;47469 B17664.176;47537 B17664.140;47681 B17664.162;47615 B17664.141;47744 B17664.163;47790 B17664.142;47825 B17664.126"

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
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15582 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-701121) 33554432, degreeTerms% "15582 1;15586 -1;31231 -1;34550 -1;34612 -1;36736 -1;40156 -1;42689 -1;42795 -1;43451 -1;40192 -1;42717 -1;42805 -1;43459 -1;46306 -1;46991 -1;47068 -1;47206 -1;44465 -1;45998 -1;46120 -1;47279 -1;46676 -1;47439 -1;47515 -1;47670 -1;46778 -1;47473 -1;47537 -1;47681 -1;47617 -1;47745 -1;47790 -1;47825 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15586 B17664.94;31231 B17664.143;34550 B17664.97;34612 B17664.128;36736 B17664.98;40156 B17664.144;42689 B17664.101;42795 B17664.178;43451 B17664.102;40192 B17664.145;42717 B17664.105;42805 B17664.132;43459 B17664.106;46306 B17664.146;46991 B17664.109;47068 B17664.134;47206 B17664.110;44465 B17664.147;45998 B17664.113;46120 B17664.136;47279 B17664.160;46676 B17664.148;47439 B17664.161;47515 B17664.179;47670 B17664.118;46778 B17664.149;47473 B17664.177;47537 B17664.140;47681 B17664.162;47617 B17664.150;47745 B17664.164;47790 B17664.142;47825 B17664.126"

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
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15582 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-119591) 4194304, degreeTerms% "15582 1;15585 -1;36910 -1;37756 -1;40100 -1;42685 -1;40156 -1;42689 -1;42795 -1;43451 -1;40592 -1;43024 -1;46262 -1;46987 -1;46306 -1;46991 -1;47068 -1;47206 -1;40695 -1;43199 -1;46661 -1;47438 -1;46676 -1;47439 -1;47515 -1;47670 -1;43396 -1;43576 -1;47615 -1;47744 -1;47617 -1;47745 -1;47790 -1;47825 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15585 B17664.94;36910 B17664.152;37756 B17664.99;40100 B17664.129;42685 B17664.100;40156 B17664.144;42689 B17664.101;42795 B17664.178;43451 B17664.102;40592 B17664.153;43024 B17664.107;46262 B17664.133;46987 B17664.108;46306 B17664.146;46991 B17664.109;47068 B17664.134;47206 B17664.110;40695 B17664.154;43199 B17664.115;46661 B17664.137;47438 B17664.175;46676 B17664.148;47439 B17664.161;47515 B17664.179;47670 B17664.118;43396 B17664.155;43576 B17664.123;47615 B17664.141;47744 B17664.163;47617 B17664.150;47745 B17664.164;47790 B17664.142;47825 B17664.126"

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
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15582 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2076617) 67108864, degreeTerms% "15582 1;15584 -1;36953 -1;37780 -1;40130 -1;42711 -1;40192 -1;42717 -1;42805 -1;43459 -1;40592 -1;43024 -1;46262 -1;46987 -1;46306 -1;46991 -1;47068 -1;47206 -1;40751 -1;43222 -1;46750 -1;47469 -1;46778 -1;47473 -1;47537 -1;47681 -1;43396 -1;43576 -1;47615 -1;47744 -1;47617 -1;47745 -1;47790 -1;47825 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15584 B17664.94;36953 B17664.165;37780 B17664.103;40130 B17664.131;42711 B17664.104;40192 B17664.145;42717 B17664.105;42805 B17664.132;43459 B17664.106;40592 B17664.153;43024 B17664.107;46262 B17664.133;46987 B17664.108;46306 B17664.146;46991 B17664.109;47068 B17664.134;47206 B17664.110;40751 B17664.157;43222 B17664.119;46750 B17664.139;47469 B17664.176;46778 B17664.149;47473 B17664.177;47537 B17664.140;47681 B17664.162;43396 B17664.155;43576 B17664.123;47615 B17664.141;47744 B17664.163;47617 B17664.150;47745 B17664.164;47790 B17664.142;47825 B17664.126"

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
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15582 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1697195) 67108864, degreeTerms% "15582 1;15583 -1;38052 -1;40519 -1;44428 -1;45993 -1;44465 -1;45998 -1;46120 -1;47279 -1;40695 -1;43199 -1;46661 -1;47438 -1;46676 -1;47439 -1;47515 -1;47670 -1;40751 -1;43222 -1;46750 -1;47469 -1;46778 -1;47473 -1;47537 -1;47681 -1;43396 -1;43576 -1;47615 -1;47744 -1;47617 -1;47745 -1;47790 -1;47825 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15583 B17664.94;38052 B17664.156;40519 B17664.111;44428 B17664.135;45993 B17664.112;44465 B17664.147;45998 B17664.113;46120 B17664.136;47279 B17664.160;40695 B17664.154;43199 B17664.115;46661 B17664.137;47438 B17664.175;46676 B17664.148;47439 B17664.161;47515 B17664.179;47670 B17664.118;40751 B17664.157;43222 B17664.119;46750 B17664.139;47469 B17664.176;46778 B17664.149;47473 B17664.177;47537 B17664.140;47681 B17664.162;43396 B17664.155;43576 B17664.123;47615 B17664.141;47744 B17664.163;47617 B17664.150;47745 B17664.164;47790 B17664.142;47825 B17664.126"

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
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15589 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-775975) 33554432, degreeTerms% "15589 1;15595 -1;30725 -1;34547 -1;34551 -1;36737 -1;37759 -1;42686 -1;42692 -1;43452 -1;37777 -1;42710 -1;42714 -1;43458 -1;43026 -1;46988 -1;46992 -1;47207 -1;40520 -1;45994 -1;45999 -1;47281 -1;43203 -1;47443 -1;47447 -1;47673 -1;43218 -1;47464 -1;47465 -1;47680 -1;43577 -1;47746 -1;47747 -1;47826 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15595 B17664.94;30725 B17664.95;34547 B17664.96;34551 B17664.97;36737 B17664.98;37759 B17664.99;42686 B17664.100;42692 B17664.101;43452 B17664.102;37777 B17664.103;42710 B17664.104;42714 B17664.105;43458 B17664.106;43026 B17664.107;46988 B17664.108;46992 B17664.109;47207 B17664.110;40520 B17664.111;45994 B17664.112;45999 B17664.113;47281 B17664.160;43203 B17664.115;47443 B17664.175;47447 B17664.161;47673 B17664.118;43218 B17664.119;47464 B17664.176;47465 B17664.177;47680 B17664.162;43577 B17664.123;47746 B17664.163;47747 B17664.164;47826 B17664.126"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15589 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1687343) 67108864, degreeTerms% "15589 1;15594 -1;31201 -1;34547 -1;34613 -1;36737 -1;40125 -1;42686 -1;42804 -1;43452 -1;40105 -1;42710 -1;42798 -1;43458 -1;46265 -1;46988 -1;47069 -1;47207 -1;44429 -1;45994 -1;46121 -1;47281 -1;46681 -1;47443 -1;47535 -1;47673 -1;46673 -1;47464 -1;47519 -1;47680 -1;47619 -1;47746 -1;47791 -1;47826 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15594 B17664.94;31201 B17664.180;34547 B17664.96;34613 B17664.181;36737 B17664.98;40125 B17664.129;42686 B17664.100;42804 B17664.130;43452 B17664.102;40105 B17664.131;42710 B17664.104;42798 B17664.182;43458 B17664.106;46265 B17664.183;46988 B17664.108;47069 B17664.184;47207 B17664.110;44429 B17664.185;45994 B17664.112;46121 B17664.186;47281 B17664.160;46681 B17664.137;47443 B17664.175;47535 B17664.138;47673 B17664.118;46673 B17664.139;47464 B17664.176;47519 B17664.187;47680 B17664.162;47619 B17664.141;47746 B17664.163;47791 B17664.188;47826 B17664.126"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15589 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-266339) 16777216, degreeTerms% "15589 1;15593 -1;31232 -1;34551 -1;34613 -1;36737 -1;40162 -1;42692 -1;42804 -1;43452 -1;40168 -1;42714 -1;42798 -1;43458 -1;46309 -1;46992 -1;47069 -1;47207 -1;44466 -1;45999 -1;46121 -1;47281 -1;46688 -1;47447 -1;47535 -1;47673 -1;46700 -1;47465 -1;47519 -1;47680 -1;47621 -1;47747 -1;47791 -1;47826 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15593 B17664.94;31232 B17664.143;34551 B17664.97;34613 B17664.181;36737 B17664.98;40162 B17664.144;42692 B17664.101;42804 B17664.130;43452 B17664.102;40168 B17664.145;42714 B17664.105;42798 B17664.182;43458 B17664.106;46309 B17664.146;46992 B17664.109;47069 B17664.184;47207 B17664.110;44466 B17664.147;45999 B17664.113;46121 B17664.186;47281 B17664.160;46688 B17664.148;47447 B17664.161;47535 B17664.138;47673 B17664.118;46700 B17664.149;47465 B17664.177;47519 B17664.187;47680 B17664.162;47621 B17664.150;47747 B17664.164;47791 B17664.188;47826 B17664.126"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15589 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-686687) 33554432, degreeTerms% "15589 1;15592 -1;36916 -1;37759 -1;40125 -1;42686 -1;40162 -1;42692 -1;42804 -1;43452 -1;40595 -1;43026 -1;46265 -1;46988 -1;46309 -1;46992 -1;47069 -1;47207 -1;40702 -1;43203 -1;46681 -1;47443 -1;46688 -1;47447 -1;47535 -1;47673 -1;43399 -1;43577 -1;47619 -1;47746 -1;47621 -1;47747 -1;47791 -1;47826 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15592 B17664.94;36916 B17664.152;37759 B17664.99;40125 B17664.129;42686 B17664.100;40162 B17664.144;42692 B17664.101;42804 B17664.130;43452 B17664.102;40595 B17664.153;43026 B17664.107;46265 B17664.183;46988 B17664.108;46309 B17664.146;46992 B17664.109;47069 B17664.184;47207 B17664.110;40702 B17664.154;43203 B17664.115;46681 B17664.137;47443 B17664.175;46688 B17664.148;47447 B17664.161;47535 B17664.138;47673 B17664.118;43399 B17664.155;43577 B17664.123;47619 B17664.141;47746 B17664.163;47621 B17664.150;47747 B17664.164;47791 B17664.188;47826 B17664.126"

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

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15589 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1120181) 67108864, degreeTerms% "15589 1;15591 -1;36924 -1;37777 -1;40105 -1;42710 -1;40168 -1;42714 -1;42798 -1;43458 -1;40595 -1;43026 -1;46265 -1;46988 -1;46309 -1;46992 -1;47069 -1;47207 -1;40719 -1;43218 -1;46673 -1;47464 -1;46700 -1;47465 -1;47519 -1;47680 -1;43399 -1;43577 -1;47619 -1;47746 -1;47621 -1;47747 -1;47791 -1;47826 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15591 B17664.94;36924 B17664.165;37777 B17664.103;40105 B17664.131;42710 B17664.104;40168 B17664.145;42714 B17664.105;42798 B17664.182;43458 B17664.106;40595 B17664.153;43026 B17664.107;46265 B17664.183;46988 B17664.108;46309 B17664.146;46992 B17664.109;47069 B17664.184;47207 B17664.110;40719 B17664.157;43218 B17664.119;46673 B17664.139;47464 B17664.176;46700 B17664.149;47465 B17664.177;47519 B17664.187;47680 B17664.162;43399 B17664.155;43577 B17664.123;47619 B17664.141;47746 B17664.163;47621 B17664.150;47747 B17664.164;47791 B17664.188;47826 B17664.126"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15589 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1048975) 33554432, degreeTerms% "15589 1;15590 -1;38053 -1;40520 -1;44429 -1;45994 -1;44466 -1;45999 -1;46121 -1;47281 -1;40702 -1;43203 -1;46681 -1;47443 -1;46688 -1;47447 -1;47535 -1;47673 -1;40719 -1;43218 -1;46673 -1;47464 -1;46700 -1;47465 -1;47519 -1;47680 -1;43399 -1;43577 -1;47619 -1;47746 -1;47621 -1;47747 -1;47791 -1;47826 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15590 B17664.94;38053 B17664.156;40520 B17664.111;44429 B17664.185;45994 B17664.112;44466 B17664.147;45999 B17664.113;46121 B17664.186;47281 B17664.160;40702 B17664.154;43203 B17664.115;46681 B17664.137;47443 B17664.175;46688 B17664.148;47447 B17664.161;47535 B17664.138;47673 B17664.118;40719 B17664.157;43218 B17664.119;46673 B17664.139;47464 B17664.176;46700 B17664.149;47465 B17664.177;47519 B17664.187;47680 B17664.162;43399 B17664.155;43577 B17664.123;47619 B17664.141;47746 B17664.163;47621 B17664.150;47747 B17664.164;47791 B17664.188;47826 B17664.126"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08159.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15596 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1620273) 67108864, degreeTerms% "15596 1;15602 -1;30726 -1;34548 -1;34552 -1;36738 -1;37760 -1;42687 -1;42693 -1;43453 -1;37781 -1;42712 -1;42718 -1;43461 -1;43028 -1;46990 -1;46993 -1;47208 -1;40516 -1;45992 -1;45996 -1;47280 -1;43201 -1;47442 -1;47445 -1;47672 -1;43220 -1;47468 -1;47471 -1;47682 -1;43578 -1;47748 -1;47749 -1;47827 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15602 B17664.94;30726 B17664.95;34548 B17664.96;34552 B17664.97;36738 B17664.98;37760 B17664.99;42687 B17664.100;42693 B17664.101;43453 B17664.102;37781 B17664.103;42712 B17664.104;42718 B17664.105;43461 B17664.106;43028 B17664.107;46990 B17664.108;46993 B17664.109;47208 B17664.110;40516 B17664.111;45992 B17664.112;45996 B17664.113;47280 B17664.160;43201 B17664.115;47442 B17664.175;47445 B17664.161;47672 B17664.118;43220 B17664.119;47468 B17664.176;47471 B17664.177;47682 B17664.162;43578 B17664.123;47748 B17664.163;47749 B17664.164;47827 B17664.126"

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
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15596 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-627681) 33554432, degreeTerms% "15596 1;15601 -1;31210 -1;34548 -1;34620 -1;36738 -1;40136 -1;42687 -1;42811 -1;43453 -1;40141 -1;42712 -1;42814 -1;43461 -1;46284 -1;46990 -1;47084 -1;47208 -1;44408 -1;45992 -1;46100 -1;47280 -1;46679 -1;47442 -1;47527 -1;47672 -1;46733 -1;47468 -1;47531 -1;47682 -1;47623 -1;47748 -1;47792 -1;47827 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15601 B17664.94;31210 B17664.127;34548 B17664.96;34620 B17664.128;36738 B17664.98;40136 B17664.129;42687 B17664.100;42811 B17664.178;43453 B17664.102;40141 B17664.131;42712 B17664.104;42814 B17664.182;43461 B17664.106;46284 B17664.133;46990 B17664.108;47084 B17664.134;47208 B17664.110;44408 B17664.135;45992 B17664.112;46100 B17664.136;47280 B17664.160;46679 B17664.137;47442 B17664.175;47527 B17664.179;47672 B17664.118;46733 B17664.139;47468 B17664.176;47531 B17664.187;47682 B17664.162;47623 B17664.141;47748 B17664.163;47792 B17664.159;47827 B17664.126"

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
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15596 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-144969) 8388608, degreeTerms% "15596 1;15600 -1;31233 -1;34552 -1;34620 -1;36738 -1;40163 -1;42693 -1;42811 -1;43453 -1;40193 -1;42718 -1;42814 -1;43461 -1;46313 -1;46993 -1;47084 -1;47208 -1;44451 -1;45996 -1;46100 -1;47280 -1;46684 -1;47445 -1;47527 -1;47672 -1;46768 -1;47471 -1;47531 -1;47682 -1;47625 -1;47749 -1;47792 -1;47827 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15600 B17664.94;31233 B17664.143;34552 B17664.97;34620 B17664.128;36738 B17664.98;40163 B17664.144;42693 B17664.101;42811 B17664.178;43453 B17664.102;40193 B17664.145;42718 B17664.105;42814 B17664.182;43461 B17664.106;46313 B17664.146;46993 B17664.109;47084 B17664.134;47208 B17664.110;44451 B17664.147;45996 B17664.113;46100 B17664.136;47280 B17664.160;46684 B17664.148;47445 B17664.161;47527 B17664.179;47672 B17664.118;46768 B17664.149;47471 B17664.177;47531 B17664.187;47682 B17664.162;47625 B17664.150;47749 B17664.164;47792 B17664.159;47827 B17664.126"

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
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15596 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-297937) 16777216, degreeTerms% "15596 1;15599 -1;36917 -1;37760 -1;40136 -1;42687 -1;40163 -1;42693 -1;42811 -1;43453 -1;40599 -1;43028 -1;46284 -1;46990 -1;46313 -1;46993 -1;47084 -1;47208 -1;40698 -1;43201 -1;46679 -1;47442 -1;46684 -1;47445 -1;47527 -1;47672 -1;43402 -1;43578 -1;47623 -1;47748 -1;47625 -1;47749 -1;47792 -1;47827 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15599 B17664.94;36917 B17664.152;37760 B17664.99;40136 B17664.129;42687 B17664.100;40163 B17664.144;42693 B17664.101;42811 B17664.178;43453 B17664.102;40599 B17664.153;43028 B17664.107;46284 B17664.133;46990 B17664.108;46313 B17664.146;46993 B17664.109;47084 B17664.134;47208 B17664.110;40698 B17664.154;43201 B17664.115;46679 B17664.137;47442 B17664.175;46684 B17664.148;47445 B17664.161;47527 B17664.179;47672 B17664.118;43402 B17664.155;43578 B17664.123;47623 B17664.141;47748 B17664.163;47625 B17664.150;47749 B17664.164;47792 B17664.159;47827 B17664.126"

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

end EN.Certificate.ReplayDegreeRows.Rows17824
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17840

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15596 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-953681) 33554432, degreeTerms% "15596 1;15598 -1;36954 -1;37781 -1;40141 -1;42712 -1;40193 -1;42718 -1;42814 -1;43461 -1;40599 -1;43028 -1;46284 -1;46990 -1;46313 -1;46993 -1;47084 -1;47208 -1;40740 -1;43220 -1;46733 -1;47468 -1;46768 -1;47471 -1;47531 -1;47682 -1;43402 -1;43578 -1;47623 -1;47748 -1;47625 -1;47749 -1;47792 -1;47827 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15598 B17664.94;36954 B17664.165;37781 B17664.103;40141 B17664.131;42712 B17664.104;40193 B17664.145;42718 B17664.105;42814 B17664.182;43461 B17664.106;40599 B17664.153;43028 B17664.107;46284 B17664.133;46990 B17664.108;46313 B17664.146;46993 B17664.109;47084 B17664.134;47208 B17664.110;40740 B17664.157;43220 B17664.119;46733 B17664.139;47468 B17664.176;46768 B17664.149;47471 B17664.177;47531 B17664.187;47682 B17664.162;43402 B17664.155;43578 B17664.123;47623 B17664.141;47748 B17664.163;47625 B17664.150;47749 B17664.164;47792 B17664.159;47827 B17664.126"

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
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15596 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-63237) 4194304, degreeTerms% "15596 1;15597 -1;38037 -1;40516 -1;44408 -1;45992 -1;44451 -1;45996 -1;46100 -1;47280 -1;40698 -1;43201 -1;46679 -1;47442 -1;46684 -1;47445 -1;47527 -1;47672 -1;40740 -1;43220 -1;46733 -1;47468 -1;46768 -1;47471 -1;47531 -1;47682 -1;43402 -1;43578 -1;47623 -1;47748 -1;47625 -1;47749 -1;47792 -1;47827 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15597 B17664.94;38037 B17664.156;40516 B17664.111;44408 B17664.135;45992 B17664.112;44451 B17664.147;45996 B17664.113;46100 B17664.136;47280 B17664.160;40698 B17664.154;43201 B17664.115;46679 B17664.137;47442 B17664.175;46684 B17664.148;47445 B17664.161;47527 B17664.179;47672 B17664.118;40740 B17664.157;43220 B17664.119;46733 B17664.139;47468 B17664.176;46768 B17664.149;47471 B17664.177;47531 B17664.187;47682 B17664.162;43402 B17664.155;43578 B17664.123;47623 B17664.141;47748 B17664.163;47625 B17664.150;47749 B17664.164;47792 B17664.159;47827 B17664.126"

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
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15603 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1627641) 67108864, degreeTerms% "15603 1;15608 -1;30727 -1;34553 -2;36739 -1;37757 -1;42690 -2;43454 -1;37778 -1;42715 -2;43462 -1;43023 -1;46994 -2;47209 -1;40518 -1;46000 -2;47282 -1;43198 -1;47440 -2;47675 -1;43217 -1;47466 -2;47685 -1;43575 -1;47743 -2;47828 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15608 B17664.94;30727 B17664.95;34553 B17664.96;34553 B17664.97;36739 B17664.98;37757 B17664.99;42690 B17664.100;42690 B17664.101;43454 B17664.102;37778 B17664.103;42715 B17664.104;42715 B17664.105;43462 B17664.106;43023 B17664.107;46994 B17664.108;46994 B17664.109;47209 B17664.110;40518 B17664.111;46000 B17664.112;46000 B17664.113;47282 B17664.160;43198 B17664.115;47440 B17664.175;47440 B17664.161;47675 B17664.118;43217 B17664.119;47466 B17664.176;47466 B17664.177;47685 B17664.162;43575 B17664.123;47743 B17664.163;47743 B17664.164;47828 B17664.126"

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
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15603 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-729571) 33554432, degreeTerms% "15603 1;15607 -1;31234 -1;34553 -1;34631 -1;36739 -1;40157 -1;42690 -1;42817 -1;43454 -1;40175 -1;42715 -1;42821 -1;43462 -1;46299 -1;46994 -1;47091 -1;47209 -1;44467 -1;46000 -1;46138 -1;47282 -1;46677 -1;47440 -1;47541 -1;47675 -1;46712 -1;47466 -1;47549 -1;47685 -1;47608 -1;47743 -1;47793 -1;47828 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15607 B17664.158;31234 B17664.127;34553 B17664.96;34631 B17664.128;36739 B17664.98;40157 B17664.129;42690 B17664.100;42817 B17664.178;43454 B17664.102;40175 B17664.131;42715 B17664.104;42821 B17664.132;43462 B17664.106;46299 B17664.133;46994 B17664.108;47091 B17664.134;47209 B17664.110;44467 B17664.135;46000 B17664.112;46138 B17664.136;47282 B17664.160;46677 B17664.137;47440 B17664.175;47541 B17664.179;47675 B17664.118;46712 B17664.139;47466 B17664.176;47549 B17664.140;47685 B17664.162;47608 B17664.141;47743 B17664.163;47793 B17664.159;47828 B17664.126"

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

noncomputable def row4 : WeightedRow := ⟨mkRat (-729571) 33554432, degreeTerms% "15603 1;15607 -1;31234 -1;34553 -1;34631 -1;36739 -1;40157 -1;42690 -1;42817 -1;43454 -1;40175 -1;42715 -1;42821 -1;43462 -1;46299 -1;46994 -1;47091 -1;47209 -1;44467 -1;46000 -1;46138 -1;47282 -1;46677 -1;47440 -1;47541 -1;47675 -1;46712 -1;47466 -1;47549 -1;47685 -1;47608 -1;47743 -1;47793 -1;47828 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15603 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1175013) 67108864, degreeTerms% "15603 1;15606 -1;36911 -1;37757 -1;40157 -2;42690 -2;42817 -1;43454 -1;40585 -1;43023 -1;46299 -2;46994 -2;47091 -1;47209 -1;40694 -1;43198 -1;46677 -2;47440 -2;47541 -1;47675 -1;43388 -1;43575 -1;47608 -2;47743 -2;47793 -1;47828 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15606 B17664.94;36911 B17664.152;37757 B17664.99;40157 B17664.129;42690 B17664.100;40157 B17664.144;42690 B17664.101;42817 B17664.178;43454 B17664.102;40585 B17664.153;43023 B17664.107;46299 B17664.133;46994 B17664.108;46299 B17664.146;46994 B17664.109;47091 B17664.134;47209 B17664.110;40694 B17664.154;43198 B17664.115;46677 B17664.137;47440 B17664.175;46677 B17664.148;47440 B17664.161;47541 B17664.179;47675 B17664.118;43388 B17664.155;43575 B17664.123;47608 B17664.141;47743 B17664.163;47608 B17664.150;47743 B17664.164;47793 B17664.159;47828 B17664.126"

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
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15603 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-865963) 67108864, degreeTerms% "15603 1;15605 -1;36933 -1;37778 -1;40175 -2;42715 -2;42821 -1;43462 -1;40585 -1;43023 -1;46299 -2;46994 -2;47091 -1;47209 -1;40709 -1;43217 -1;46712 -2;47466 -2;47549 -1;47685 -1;43388 -1;43575 -1;47608 -2;47743 -2;47793 -1;47828 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15605 B17664.94;36933 B17664.165;37778 B17664.103;40175 B17664.131;42715 B17664.104;40175 B17664.145;42715 B17664.105;42821 B17664.132;43462 B17664.106;40585 B17664.153;43023 B17664.107;46299 B17664.133;46994 B17664.108;46299 B17664.146;46994 B17664.109;47091 B17664.134;47209 B17664.110;40709 B17664.157;43217 B17664.119;46712 B17664.139;47466 B17664.176;46712 B17664.149;47466 B17664.177;47549 B17664.140;47685 B17664.162;43388 B17664.155;43575 B17664.123;47608 B17664.141;47743 B17664.163;47608 B17664.150;47743 B17664.164;47793 B17664.159;47828 B17664.126"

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
  DegreeReuse.fromVerified 4 ⟨8159, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15603 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1659615) 67108864, degreeTerms% "15603 1;15604 -1;38051 -1;40518 -1;44467 -2;46000 -2;46138 -1;47282 -1;40694 -1;43198 -1;46677 -2;47440 -2;47541 -1;47675 -1;40709 -1;43217 -1;46712 -2;47466 -2;47549 -1;47685 -1;43388 -1;43575 -1;47608 -2;47743 -2;47793 -1;47828 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15604 B17664.94;38051 B17664.156;40518 B17664.111;44467 B17664.135;46000 B17664.112;44467 B17664.147;46000 B17664.113;46138 B17664.136;47282 B17664.160;40694 B17664.154;43198 B17664.115;46677 B17664.137;47440 B17664.175;46677 B17664.148;47440 B17664.161;47541 B17664.179;47675 B17664.118;40709 B17664.157;43217 B17664.119;46712 B17664.139;47466 B17664.176;46712 B17664.149;47466 B17664.177;47549 B17664.140;47685 B17664.162;43388 B17664.155;43575 B17664.123;47608 B17664.141;47743 B17664.163;47608 B17664.150;47743 B17664.164;47793 B17664.159;47828 B17664.126"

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
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15609 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-56305) 8388608, degreeTerms% "15609 1;15613 -1;30728 -1;34554 -2;36740 -1;37782 -2;42719 -4;43464 -2;43029 -1;47006 -2;47211 -1;40504 -1;45968 -2;47276 -1;43204 -2;47448 -4;47677 -2;43579 -1;47751 -2;47829 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15613 B17664.94;30728 B17664.95;34554 B17664.96;34554 B17664.97;36740 B17664.98;37782 B17664.99;42719 B17664.100;42719 B17664.101;43464 B17664.102;37782 B17664.103;42719 B17664.104;42719 B17664.105;43464 B17664.106;43029 B17664.107;47006 B17664.108;47006 B17664.109;47211 B17664.110;40504 B17664.111;45968 B17664.112;45968 B17664.113;47276 B17664.114;43204 B17664.115;47448 B17664.175;47448 B17664.161;47677 B17664.118;43204 B17664.119;47448 B17664.176;47448 B17664.177;47677 B17664.122;43579 B17664.123;47751 B17664.163;47751 B17664.164;47829 B17664.126"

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
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15609 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-503451) 33554432, degreeTerms% "15609 1;15612 -1;31235 -1;34554 -1;34632 -1;36740 -1;40194 -2;42719 -2;42823 -2;43464 -2;46329 -1;47006 -1;47094 -1;47211 -1;44441 -1;45968 -1;46129 -1;47276 -1;46759 -2;47448 -2;47543 -2;47677 -2;47640 -1;47751 -1;47794 -1;47829 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15612 B17664.158;31235 B17664.127;34554 B17664.96;34632 B17664.128;36740 B17664.98;40194 B17664.129;42719 B17664.100;42823 B17664.130;43464 B17664.102;40194 B17664.131;42719 B17664.104;42823 B17664.132;43464 B17664.106;46329 B17664.133;47006 B17664.108;47094 B17664.134;47211 B17664.110;44441 B17664.135;45968 B17664.112;46129 B17664.136;47276 B17664.114;46759 B17664.137;47448 B17664.175;47543 B17664.138;47677 B17664.118;46759 B17664.139;47448 B17664.176;47543 B17664.140;47677 B17664.122;47640 B17664.141;47751 B17664.163;47794 B17664.159;47829 B17664.126"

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

noncomputable def row10 : WeightedRow := ⟨mkRat (-503451) 33554432, degreeTerms% "15609 1;15612 -1;31235 -1;34554 -1;34632 -1;36740 -1;40194 -2;42719 -2;42823 -2;43464 -2;46329 -1;47006 -1;47094 -1;47211 -1;44441 -1;45968 -1;46129 -1;47276 -1;46759 -2;47448 -2;47543 -2;47677 -2;47640 -1;47751 -1;47794 -1;47829 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15609 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (163243) 67108864, degreeTerms% "15609 1;15611 -1;36955 -1;37782 -1;40194 -2;42719 -2;42823 -1;43464 -1;40616 -1;43029 -1;46329 -2;47006 -2;47094 -1;47211 -1;40731 -1;43204 -1;46759 -2;47448 -2;47543 -1;47677 -1;43423 -1;43579 -1;47640 -2;47751 -2;47794 -1;47829 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15611 B17664.151;36955 B17664.152;37782 B17664.99;40194 B17664.129;42719 B17664.100;40194 B17664.144;42719 B17664.101;42823 B17664.130;43464 B17664.102;40616 B17664.153;43029 B17664.107;46329 B17664.133;47006 B17664.108;46329 B17664.146;47006 B17664.109;47094 B17664.134;47211 B17664.110;40731 B17664.154;43204 B17664.115;46759 B17664.137;47448 B17664.175;46759 B17664.148;47448 B17664.161;47543 B17664.138;47677 B17664.118;43423 B17664.155;43579 B17664.123;47640 B17664.141;47751 B17664.163;47640 B17664.150;47751 B17664.164;47794 B17664.159;47829 B17664.126"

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

noncomputable def row12 : WeightedRow := ⟨mkRat (163243) 67108864, degreeTerms% "15609 1;15611 -1;36955 -1;37782 -1;40194 -2;42719 -2;42823 -1;43464 -1;40616 -1;43029 -1;46329 -2;47006 -2;47094 -1;47211 -1;40731 -1;43204 -1;46759 -2;47448 -2;47543 -1;47677 -1;43423 -1;43579 -1;47640 -2;47751 -2;47794 -1;47829 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15609 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-141553) 33554432, degreeTerms% "15609 1;15610 -1;38027 -1;40504 -1;44441 -2;45968 -2;46129 -1;47276 -1;40731 -2;43204 -2;46759 -4;47448 -4;47543 -2;47677 -2;43423 -1;43579 -1;47640 -2;47751 -2;47794 -1;47829 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15610 B17664.94;38027 B17664.156;40504 B17664.111;44441 B17664.135;45968 B17664.112;44441 B17664.147;45968 B17664.113;46129 B17664.136;47276 B17664.114;40731 B17664.154;43204 B17664.115;46759 B17664.137;47448 B17664.175;46759 B17664.148;47448 B17664.161;47543 B17664.138;47677 B17664.118;40731 B17664.157;43204 B17664.119;46759 B17664.139;47448 B17664.176;46759 B17664.149;47448 B17664.177;47543 B17664.140;47677 B17664.122;43423 B17664.155;43579 B17664.123;47640 B17664.141;47751 B17664.163;47640 B17664.150;47751 B17664.164;47794 B17664.159;47829 B17664.126"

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
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15614 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1917369) 67108864, degreeTerms% "15614 1;15620 -1;30730 -1;34556 -1;34559 -1;36742 -1;37784 -1;42721 -1;42725 -1;43465 -1;37787 -1;42722 -1;42728 -1;43466 -1;43033 -1;47007 -1;47010 -1;47212 -1;40511 -1;45973 -1;45977 -1;47280 -1;43209 -1;47452 -1;47453 -1;47679 -1;43213 -1;47457 -1;47461 -1;47682 -1;43582 -1;47754 -1;47755 -1;47831 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15620 B17664.94;30730 B17664.95;34556 B17664.96;34559 B17664.97;36742 B17664.98;37784 B17664.99;42721 B17664.100;42725 B17664.101;43465 B17664.102;37787 B17664.103;42722 B17664.104;42728 B17664.105;43466 B17664.106;43033 B17664.107;47007 B17664.108;47010 B17664.109;47212 B17664.110;40511 B17664.111;45973 B17664.112;45977 B17664.113;47280 B17664.114;43209 B17664.115;47452 B17664.175;47453 B17664.161;47679 B17664.118;43213 B17664.119;47457 B17664.176;47461 B17664.177;47682 B17664.122;43582 B17664.123;47754 B17664.163;47755 B17664.164;47831 B17664.126"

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
  DegreeReuse.fromVerified 4 ⟨8159, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v15614 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1489873) 67108864, degreeTerms% "15614 1;15619 -1;31202 -1;34556 -1;34614 -1;36742 -1;40106 -1;42721 -1;42799 -1;43465 -1;40131 -1;42722 -1;42806 -1;43466 -1;46269 -1;47007 -1;47070 -1;47212 -1;44424 -1;45973 -1;46118 -1;47280 -1;46669 -1;47452 -1;47518 -1;47679 -1;46746 -1;47457 -1;47536 -1;47682 -1;47623 -1;47754 -1;47792 -1;47831 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "15619 B17664.94;31202 B17664.127;34556 B17664.96;34614 B17664.128;36742 B17664.98;40106 B17664.129;42721 B17664.100;42799 B17664.178;43465 B17664.102;40131 B17664.131;42722 B17664.104;42806 B17664.132;43466 B17664.106;46269 B17664.133;47007 B17664.108;47070 B17664.134;47212 B17664.110;44424 B17664.135;45973 B17664.112;46118 B17664.136;47280 B17664.114;46669 B17664.137;47452 B17664.175;47518 B17664.179;47679 B17664.118;46746 B17664.139;47457 B17664.176;47536 B17664.140;47682 B17664.122;47623 B17664.166;47754 B17664.163;47792 B17664.142;47831 B17664.126"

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

end EN.Certificate.ReplayDegreeRows.Rows17840
end
