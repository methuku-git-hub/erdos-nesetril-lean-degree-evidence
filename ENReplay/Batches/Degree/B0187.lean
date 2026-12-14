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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayDegreeMaskMoves.Rows11904
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885
public import ENReplay.Keys.P019
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P042
public import ENReplay.Keys.P044
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P057
public import ENReplay.Keys.P061
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows11968

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09827 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (174661) 67108864, degreeTerms% "09827 1;09828 -1;26019 -1;27661 -1;32218 -1;32425 -1;29121 -1;29829 -1;33383 -1;33672 -1;28672 -1;34985 -1;38501 -1;38618 -1;37277 -1;37414 -1;39446 -1;39628 -1;31402 -1;38813 -1;39157 -1;40917 -1;40960 -1;41013 -1;41194 -1;41285 -1;33538 -1;39297 -1;40371 -1;41508 -1;41556 -1;41605 -1;41696 -1;41801 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09828 B11904.82;26019 B11904.145;27661 B11904.99;32218 B11904.123;32425 B11904.100;29121 B11904.135;29829 B11904.101;33383 B11904.124;33672 B11904.102;28672 B11904.141;34985 B11904.103;38501 B11904.125;38618 B11904.104;37277 B11904.136;37414 B11904.105;39446 B11904.126;39628 B11904.106;31402 B11904.144;38813 B11904.147;39157 B11904.127;40917 B11904.108;40960 B11904.148;41013 B11904.109;41194 B11904.128;41285 B11904.110;33538 B11904.142;39297 B11904.111;40371 B11904.129;41508 B11904.112;41556 B11904.138;41605 B11904.113;41696 B11904.130;41801 B11904.114"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09834 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-915259) 67108864, degreeTerms% "09834 1;09840 -1;18304 -1;20241 -1;20282 -1;21192 -1;24948 -1;28716 -1;28784 -1;31546 -1;27572 -1;29761 -1;32375 -1;33591 -1;32767 -1;37134 -1;38538 -1;39352 -1;27657 -1;32424 -1;29828 -1;33671 -1;34987 -1;38619 -1;37415 -1;39629 -1;38828 -1;40918 -1;41014 -1;41286 -1;39341 -1;41509 -1;41606 -1;41802 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09840 B11904.82;18304 B11904.83;20241 B11904.84;20282 B11904.85;21192 B11904.86;24948 B11904.87;28716 B11904.88;28784 B11904.89;31546 B11904.90;27572 B11904.91;29761 B11904.92;32375 B11904.93;33591 B11904.94;32767 B11904.95;37134 B11904.96;38538 B11904.97;39352 B11904.98;27657 B11904.99;32424 B11904.100;29828 B11904.101;33671 B11904.102;34987 B11904.103;38619 B11904.104;37415 B11904.105;39629 B11904.106;38828 B11904.107;40918 B11904.108;41014 B11904.109;41286 B11904.110;39341 B11904.111;41509 B11904.112;41606 B11904.113;41802 B11904.114"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09834 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-76631) 4194304, degreeTerms% "09834 1;09839 -1;19055 -1;20241 -1;21103 -1;21192 -1;27729 -1;28716 -1;31413 -1;31546 -1;27815 -1;29761 -1;33339 -1;33591 -1;33218 -1;37134 -1;39195 -1;39352 -1;32216 -1;32424 -1;33382 -1;33671 -1;38502 -1;38619 -1;39447 -1;39629 -1;39175 -1;40918 -1;41195 -1;41286 -1;40403 -1;41509 -1;41697 -1;41802 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09839 B11904.82;19055 B11904.115;20241 B11904.84;21103 B11904.150;21192 B11904.86;27729 B11904.117;28716 B11904.88;31413 B11904.118;31546 B11904.90;27815 B11904.119;29761 B11904.92;33339 B11904.151;33591 B11904.94;33218 B11904.121;37134 B11904.96;39195 B11904.122;39352 B11904.98;32216 B11904.123;32424 B11904.100;33382 B11904.124;33671 B11904.102;38502 B11904.125;38619 B11904.104;39447 B11904.126;39629 B11904.106;39175 B11904.127;40918 B11904.108;41195 B11904.128;41286 B11904.110;40403 B11904.129;41509 B11904.112;41697 B11904.130;41802 B11904.114"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09834 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-403425) 67108864, degreeTerms% "09834 1;09838 -1;19534 -1;20282 -1;21103 -1;21192 -1;28320 -1;28784 -1;31413 -1;31546 -1;32160 -1;32375 -1;33339 -1;33591 -1;38451 -1;38538 -1;39195 -1;39352 -1;29119 -1;29828 -1;33382 -1;33671 -1;37279 -1;37415 -1;39447 -1;39629 -1;40960 -1;41014 -1;41195 -1;41286 -1;41557 -1;41606 -1;41697 -1;41802 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09838 B11904.82;19534 B11904.131;20282 B11904.85;21103 B11904.150;21192 B11904.86;28320 B11904.132;28784 B11904.89;31413 B11904.118;31546 B11904.90;32160 B11904.133;32375 B11904.93;33339 B11904.151;33591 B11904.94;38451 B11904.134;38538 B11904.97;39195 B11904.122;39352 B11904.98;29119 B11904.135;29828 B11904.101;33382 B11904.124;33671 B11904.102;37279 B11904.136;37415 B11904.105;39447 B11904.126;39629 B11904.106;40960 B11904.137;41014 B11904.109;41195 B11904.128;41286 B11904.110;41557 B11904.138;41606 B11904.113;41697 B11904.130;41802 B11904.114"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09834 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-489445) 33554432, degreeTerms% "09834 1;09837 -1;22267 -1;24948 -1;27729 -1;28716 -1;28320 -1;28784 -1;31413 -1;31546 -1;23724 -1;32767 -1;33218 -1;37134 -1;38451 -1;38538 -1;39195 -1;39352 -1;28698 -1;34987 -1;38502 -1;38619 -1;37279 -1;37415 -1;39447 -1;39629 -1;33580 -1;39341 -1;40403 -1;41509 -1;41557 -1;41606 -1;41697 -1;41802 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09837 B11904.82;22267 B11904.139;24948 B11904.87;27729 B11904.117;28716 B11904.88;28320 B11904.132;28784 B11904.89;31413 B11904.118;31546 B11904.90;23724 B11904.140;32767 B11904.95;33218 B11904.121;37134 B11904.96;38451 B11904.134;38538 B11904.97;39195 B11904.122;39352 B11904.98;28698 B11904.141;34987 B11904.103;38502 B11904.125;38619 B11904.104;37279 B11904.136;37415 B11904.105;39447 B11904.126;39629 B11904.106;33580 B11904.142;39341 B11904.111;40403 B11904.129;41509 B11904.112;41557 B11904.138;41606 B11904.113;41697 B11904.130;41802 B11904.114"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09834 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1060099) 67108864, degreeTerms% "09834 1;09836 -1;22750 -1;27572 -1;27815 -1;29761 -1;32160 -1;32375 -1;33339 -1;33591 -1;23724 -1;32767 -1;33218 -1;37134 -1;38451 -1;38538 -1;39195 -1;39352 -1;31402 -1;38828 -1;39175 -1;40918 -1;40960 -1;41014 -1;41195 -1;41286 -1;33580 -1;39341 -1;40403 -1;41509 -1;41557 -1;41606 -1;41697 -1;41802 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09836 B11904.82;22750 B11904.143;27572 B11904.91;27815 B11904.119;29761 B11904.92;32160 B11904.133;32375 B11904.93;33339 B11904.151;33591 B11904.94;23724 B11904.140;32767 B11904.95;33218 B11904.121;37134 B11904.96;38451 B11904.134;38538 B11904.97;39195 B11904.122;39352 B11904.98;31402 B11904.149;38828 B11904.107;39175 B11904.127;40918 B11904.108;40960 B11904.137;41014 B11904.109;41195 B11904.128;41286 B11904.110;33580 B11904.142;39341 B11904.111;40403 B11904.129;41509 B11904.112;41557 B11904.138;41606 B11904.113;41697 B11904.130;41802 B11904.114"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09834 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-706559) 33554432, degreeTerms% "09834 1;09835 -1;25995 -1;27657 -1;32216 -1;32424 -1;29119 -1;29828 -1;33382 -1;33671 -1;28698 -1;34987 -1;38502 -1;38619 -1;37279 -1;37415 -1;39447 -1;39629 -1;31402 -1;38828 -1;39175 -1;40918 -1;40960 -1;41014 -1;41195 -1;41286 -1;33580 -1;39341 -1;40403 -1;41509 -1;41557 -1;41606 -1;41697 -1;41802 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09835 B11904.82;25995 B11904.145;27657 B11904.99;32216 B11904.123;32424 B11904.100;29119 B11904.135;29828 B11904.101;33382 B11904.124;33671 B11904.102;28698 B11904.141;34987 B11904.103;38502 B11904.125;38619 B11904.104;37279 B11904.136;37415 B11904.105;39447 B11904.126;39629 B11904.106;31402 B11904.149;38828 B11904.107;39175 B11904.127;40918 B11904.108;40960 B11904.137;41014 B11904.109;41195 B11904.128;41286 B11904.110;33580 B11904.142;39341 B11904.111;40403 B11904.129;41509 B11904.112;41557 B11904.138;41606 B11904.113;41697 B11904.130;41802 B11904.114"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09841 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-142857) 16777216, degreeTerms% "09841 1;09847 -1;18305 -1;20242 -1;20279 -1;21193 -1;24946 -1;28717 -1;28780 -1;31547 -1;27573 -1;29764 -1;32377 -1;33594 -1;32742 -1;37136 -1;38542 -1;39356 -1;27659 -1;32422 -1;29826 -1;33668 -1;34984 -1;38615 -1;37410 -1;39623 -1;38820 -1;40922 -1;41011 -1;41287 -1;39306 -1;41510 -1;41603 -1;41803 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09847 B11904.82;18305 B11904.83;20242 B11904.84;20279 B11904.85;21193 B11904.86;24946 B11904.87;28717 B11904.88;28780 B11904.89;31547 B11904.90;27573 B11904.91;29764 B11904.92;32377 B11904.93;33594 B11904.94;32742 B11904.95;37136 B11904.96;38542 B11904.97;39356 B11904.98;27659 B11904.99;32422 B11904.100;29826 B11904.101;33668 B11904.102;34984 B11904.103;38615 B11904.104;37410 B11904.105;39623 B11904.106;38820 B11904.147;40922 B11904.108;41011 B11904.109;41287 B11904.110;39306 B11904.111;41510 B11904.112;41603 B11904.113;41803 B11904.114"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09841 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1050559) 67108864, degreeTerms% "09841 1;09846 -1;19060 -1;20242 -1;21104 -1;21193 -1;27733 -1;28717 -1;31414 -1;31547 -1;27822 -1;29764 -1;33341 -1;33594 -1;33195 -1;37136 -1;39199 -1;39356 -1;32214 -1;32422 -1;33379 -1;33668 -1;38498 -1;38615 -1;39441 -1;39623 -1;39170 -1;40922 -1;41196 -1;41287 -1;40388 -1;41510 -1;41698 -1;41803 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09846 B11904.82;19060 B11904.115;20242 B11904.84;21104 B11904.116;21193 B11904.86;27733 B11904.117;28717 B11904.88;31414 B11904.118;31547 B11904.90;27822 B11904.119;29764 B11904.92;33341 B11904.120;33594 B11904.94;33195 B11904.121;37136 B11904.96;39199 B11904.122;39356 B11904.98;32214 B11904.123;32422 B11904.100;33379 B11904.124;33668 B11904.102;38498 B11904.125;38615 B11904.104;39441 B11904.126;39623 B11904.106;39170 B11904.127;40922 B11904.108;41196 B11904.128;41287 B11904.110;40388 B11904.129;41510 B11904.112;41698 B11904.130;41803 B11904.114"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09841 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1248377) 33554432, degreeTerms% "09841 1;09845 -1;19508 -1;20279 -1;21104 -1;21193 -1;28316 -1;28780 -1;31414 -1;31547 -1;32163 -1;32377 -1;33341 -1;33594 -1;38453 -1;38542 -1;39199 -1;39356 -1;29086 -1;29826 -1;33379 -1;33668 -1;37273 -1;37410 -1;39441 -1;39623 -1;40958 -1;41011 -1;41196 -1;41287 -1;41554 -1;41603 -1;41698 -1;41803 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09845 B11904.82;19508 B11904.131;20279 B11904.85;21104 B11904.116;21193 B11904.86;28316 B11904.132;28780 B11904.89;31414 B11904.118;31547 B11904.90;32163 B11904.133;32377 B11904.93;33341 B11904.120;33594 B11904.94;38453 B11904.134;38542 B11904.97;39199 B11904.122;39356 B11904.98;29086 B11904.135;29826 B11904.101;33379 B11904.124;33668 B11904.102;37273 B11904.136;37410 B11904.105;39441 B11904.126;39623 B11904.106;40958 B11904.137;41011 B11904.109;41196 B11904.128;41287 B11904.110;41554 B11904.138;41603 B11904.113;41698 B11904.130;41803 B11904.114"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09841 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-631027) 33554432, degreeTerms% "09841 1;09844 -1;22247 -1;24946 -1;27733 -1;28717 -1;28316 -1;28780 -1;31414 -1;31547 -1;23709 -1;32742 -1;33195 -1;37136 -1;38453 -1;38542 -1;39199 -1;39356 -1;28680 -1;34984 -1;38498 -1;38615 -1;37273 -1;37410 -1;39441 -1;39623 -1;33555 -1;39306 -1;40388 -1;41510 -1;41554 -1;41603 -1;41698 -1;41803 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09844 B11904.82;22247 B11904.139;24946 B11904.87;27733 B11904.117;28717 B11904.88;28316 B11904.132;28780 B11904.89;31414 B11904.118;31547 B11904.90;23709 B11904.140;32742 B11904.95;33195 B11904.121;37136 B11904.96;38453 B11904.134;38542 B11904.97;39199 B11904.122;39356 B11904.98;28680 B11904.141;34984 B11904.103;38498 B11904.125;38615 B11904.104;37273 B11904.136;37410 B11904.105;39441 B11904.126;39623 B11904.106;33555 B11904.142;39306 B11904.111;40388 B11904.129;41510 B11904.112;41554 B11904.138;41603 B11904.113;41698 B11904.130;41803 B11904.114"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09841 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-660159) 33554432, degreeTerms% "09841 1;09843 -1;22745 -1;27573 -1;27822 -1;29764 -1;32163 -1;32377 -1;33341 -1;33594 -1;23709 -1;32742 -1;33195 -1;37136 -1;38453 -1;38542 -1;39199 -1;39356 -1;31405 -1;38820 -1;39170 -1;40922 -1;40958 -1;41011 -1;41196 -1;41287 -1;33555 -1;39306 -1;40388 -1;41510 -1;41554 -1;41603 -1;41698 -1;41803 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09843 B11904.82;22745 B11904.143;27573 B11904.91;27822 B11904.119;29764 B11904.92;32163 B11904.133;32377 B11904.93;33341 B11904.120;33594 B11904.94;23709 B11904.140;32742 B11904.95;33195 B11904.121;37136 B11904.96;38453 B11904.134;38542 B11904.97;39199 B11904.122;39356 B11904.98;31405 B11904.144;38820 B11904.147;39170 B11904.127;40922 B11904.108;40958 B11904.137;41011 B11904.109;41196 B11904.128;41287 B11904.110;33555 B11904.142;39306 B11904.111;40388 B11904.129;41510 B11904.112;41554 B11904.138;41603 B11904.113;41698 B11904.130;41803 B11904.114"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09841 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1016211) 67108864, degreeTerms% "09841 1;09842 -1;26018 -1;27659 -1;32214 -1;32422 -1;29086 -1;29826 -1;33379 -1;33668 -1;28680 -1;34984 -1;38498 -1;38615 -1;37273 -1;37410 -1;39441 -1;39623 -1;31405 -1;38820 -1;39170 -1;40922 -1;40958 -1;41011 -1;41196 -1;41287 -1;33555 -1;39306 -1;40388 -1;41510 -1;41554 -1;41603 -1;41698 -1;41803 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09842 B11904.82;26018 B11904.145;27659 B11904.99;32214 B11904.123;32422 B11904.100;29086 B11904.135;29826 B11904.101;33379 B11904.124;33668 B11904.102;28680 B11904.141;34984 B11904.103;38498 B11904.125;38615 B11904.104;37273 B11904.136;37410 B11904.105;39441 B11904.126;39623 B11904.106;31405 B11904.144;38820 B11904.147;39170 B11904.127;40922 B11904.108;40958 B11904.137;41011 B11904.109;41196 B11904.128;41287 B11904.110;33555 B11904.142;39306 B11904.111;40388 B11904.129;41510 B11904.112;41554 B11904.138;41603 B11904.113;41698 B11904.130;41803 B11904.114"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09848 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-101) 131072, degreeTerms% "09848 1;09854 -1;18306 -1;20243 -1;20280 -1;21194 -1;24949 -1;28718 -1;28782 -1;31548 -1;27569 -1;29762 -1;32376 -1;33593 -1;32760 -1;37138 -1;38543 -1;39357 -1;27660 -1;32423 -1;29827 -1;33669 -1;34989 -1;38616 -1;37411 -1;39624 -1;38819 -1;40921 -1;41012 -1;41288 -1;39327 -1;41511 -1;41604 -1;41804 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09854 B11904.82;18306 B11904.83;20243 B11904.84;20280 B11904.85;21194 B11904.86;24949 B11904.87;28718 B11904.88;28782 B11904.89;31548 B11904.90;27569 B11904.91;29762 B11904.92;32376 B11904.93;33593 B11904.94;32760 B11904.95;37138 B11904.96;38543 B11904.97;39357 B11904.98;27660 B11904.99;32423 B11904.100;29827 B11904.101;33669 B11904.102;34989 B11904.103;38616 B11904.104;37411 B11904.105;39624 B11904.106;38819 B11904.107;40921 B11904.108;41012 B11904.109;41288 B11904.110;39327 B11904.111;41511 B11904.112;41604 B11904.113;41804 B11904.114"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09848 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (220495) 33554432, degreeTerms% "09848 1;09853 -1;19061 -1;20243 -1;21105 -1;21194 -1;27735 -1;28718 -1;31416 -1;31548 -1;27818 -1;29762 -1;33340 -1;33593 -1;33213 -1;37138 -1;39200 -1;39357 -1;32215 -1;32423 -1;33380 -1;33669 -1;38499 -1;38616 -1;39442 -1;39624 -1;39149 -1;40921 -1;41197 -1;41288 -1;40400 -1;41511 -1;41699 -1;41804 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09853 B11904.82;19061 B11904.115;20243 B11904.84;21105 B11904.150;21194 B11904.86;27735 B11904.117;28718 B11904.88;31416 B11904.118;31548 B11904.90;27818 B11904.119;29762 B11904.92;33340 B11904.151;33593 B11904.94;33213 B11904.121;37138 B11904.96;39200 B11904.122;39357 B11904.98;32215 B11904.123;32423 B11904.100;33380 B11904.124;33669 B11904.102;38499 B11904.125;38616 B11904.104;39442 B11904.126;39624 B11904.106;39149 B11904.127;40921 B11904.108;41197 B11904.128;41288 B11904.110;40400 B11904.129;41511 B11904.112;41699 B11904.130;41804 B11904.114"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09848 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-572151) 33554432, degreeTerms% "09848 1;09852 -1;19516 -1;20280 -1;21105 -1;21194 -1;28318 -1;28782 -1;31416 -1;31548 -1;32161 -1;32376 -1;33340 -1;33593 -1;38454 -1;38543 -1;39200 -1;39357 -1;29103 -1;29827 -1;33380 -1;33669 -1;37275 -1;37411 -1;39442 -1;39624 -1;40959 -1;41012 -1;41197 -1;41288 -1;41555 -1;41604 -1;41699 -1;41804 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09852 B11904.82;19516 B11904.131;20280 B11904.85;21105 B11904.150;21194 B11904.86;28318 B11904.132;28782 B11904.89;31416 B11904.118;31548 B11904.90;32161 B11904.133;32376 B11904.93;33340 B11904.151;33593 B11904.94;38454 B11904.134;38543 B11904.97;39200 B11904.122;39357 B11904.98;29103 B11904.135;29827 B11904.101;33380 B11904.124;33669 B11904.102;37275 B11904.136;37411 B11904.105;39442 B11904.126;39624 B11904.106;40959 B11904.137;41012 B11904.109;41197 B11904.128;41288 B11904.110;41555 B11904.138;41604 B11904.113;41699 B11904.130;41804 B11904.114"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows11968
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11984

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09848 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (81357) 33554432, degreeTerms% "09848 1;09851 -1;22262 -1;24949 -1;27735 -1;28718 -1;28318 -1;28782 -1;31416 -1;31548 -1;23719 -1;32760 -1;33213 -1;37138 -1;38454 -1;38543 -1;39200 -1;39357 -1;28707 -1;34989 -1;38499 -1;38616 -1;37275 -1;37411 -1;39442 -1;39624 -1;33573 -1;39327 -1;40400 -1;41511 -1;41555 -1;41604 -1;41699 -1;41804 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09851 B11904.82;22262 B11904.139;24949 B11904.87;27735 B11904.117;28718 B11904.88;28318 B11904.132;28782 B11904.89;31416 B11904.118;31548 B11904.90;23719 B11904.140;32760 B11904.95;33213 B11904.121;37138 B11904.96;38454 B11904.134;38543 B11904.97;39200 B11904.122;39357 B11904.98;28707 B11904.141;34989 B11904.103;38499 B11904.125;38616 B11904.104;37275 B11904.136;37411 B11904.105;39442 B11904.126;39624 B11904.106;33573 B11904.142;39327 B11904.111;40400 B11904.129;41511 B11904.112;41555 B11904.138;41604 B11904.113;41699 B11904.130;41804 B11904.114"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09848 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-390201) 33554432, degreeTerms% "09848 1;09850 -1;22723 -1;27569 -1;27818 -1;29762 -1;32161 -1;32376 -1;33340 -1;33593 -1;23719 -1;32760 -1;33213 -1;37138 -1;38454 -1;38543 -1;39200 -1;39357 -1;31390 -1;38819 -1;39149 -1;40921 -1;40959 -1;41012 -1;41197 -1;41288 -1;33573 -1;39327 -1;40400 -1;41511 -1;41555 -1;41604 -1;41699 -1;41804 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09850 B11904.82;22723 B11904.143;27569 B11904.91;27818 B11904.119;29762 B11904.92;32161 B11904.133;32376 B11904.93;33340 B11904.151;33593 B11904.94;23719 B11904.140;32760 B11904.95;33213 B11904.121;37138 B11904.96;38454 B11904.134;38543 B11904.97;39200 B11904.122;39357 B11904.98;31390 B11904.149;38819 B11904.107;39149 B11904.127;40921 B11904.108;40959 B11904.137;41012 B11904.109;41197 B11904.128;41288 B11904.110;33573 B11904.142;39327 B11904.111;40400 B11904.129;41511 B11904.112;41555 B11904.138;41604 B11904.113;41699 B11904.130;41804 B11904.114"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09848 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-545083) 33554432, degreeTerms% "09848 1;09849 -1;26020 -1;27660 -1;32215 -1;32423 -1;29103 -1;29827 -1;33380 -1;33669 -1;28707 -1;34989 -1;38499 -1;38616 -1;37275 -1;37411 -1;39442 -1;39624 -1;31390 -1;38819 -1;39149 -1;40921 -1;40959 -1;41012 -1;41197 -1;41288 -1;33573 -1;39327 -1;40400 -1;41511 -1;41555 -1;41604 -1;41699 -1;41804 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09849 B11904.82;26020 B11904.145;27660 B11904.99;32215 B11904.123;32423 B11904.100;29103 B11904.135;29827 B11904.101;33380 B11904.124;33669 B11904.102;28707 B11904.141;34989 B11904.103;38499 B11904.125;38616 B11904.104;37275 B11904.136;37411 B11904.105;39442 B11904.126;39624 B11904.106;31390 B11904.149;38819 B11904.107;39149 B11904.127;40921 B11904.108;40959 B11904.137;41012 B11904.109;41197 B11904.128;41288 B11904.110;33573 B11904.142;39327 B11904.111;40400 B11904.129;41511 B11904.112;41555 B11904.138;41604 B11904.113;41699 B11904.130;41804 B11904.114"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09855 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (442093) 67108864, degreeTerms% "09855 1;09861 -1;18307 -1;20244 -1;20283 -1;21195 -1;24931 -1;28720 -1;28786 -1;31550 -1;27574 -1;29775 -1;32389 -1;33617 -1;32708 -1;37139 -1;38555 -1;39370 -1;27645 -1;32437 -1;29831 -1;33695 -1;34961 -1;38622 -1;37394 -1;39630 -1;38796 -1;40923 -1;41015 -1;41289 -1;39267 -1;41512 -1;41607 -1;41805 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09861 B11904.82;18307 B11904.83;20244 B11904.84;20283 B11904.85;21195 B11904.86;24931 B11904.87;28720 B11904.88;28786 B11904.89;31550 B11904.90;27574 B11904.91;29775 B11904.92;32389 B11904.93;33617 B11904.94;32708 B11904.95;37139 B11904.96;38555 B11904.97;39370 B11904.98;27645 B11904.99;32437 B11904.100;29831 B11904.152;33695 B11904.102;34961 B11904.103;38622 B11904.104;37394 B11904.146;39630 B11904.106;38796 B11904.147;40923 B11904.153;41015 B11904.109;41289 B11904.110;39267 B11904.111;41512 B11904.112;41607 B11904.113;41805 B11904.114"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09855 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (265361) 67108864, degreeTerms% "09855 1;09860 -1;19083 -1;20244 -1;21106 -1;21195 -1;27744 -1;28720 -1;31418 -1;31550 -1;27862 -1;29775 -1;33353 -1;33617 -1;33172 -1;37139 -1;39201 -1;39370 -1;32229 -1;32437 -1;33395 -1;33695 -1;38505 -1;38622 -1;39448 -1;39630 -1;39161 -1;40923 -1;41198 -1;41289 -1;40373 -1;41512 -1;41700 -1;41805 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09860 B11904.82;19083 B11904.115;20244 B11904.84;21106 B11904.116;21195 B11904.86;27744 B11904.117;28720 B11904.88;31418 B11904.118;31550 B11904.90;27862 B11904.119;29775 B11904.92;33353 B11904.120;33617 B11904.94;33172 B11904.121;37139 B11904.96;39201 B11904.122;39370 B11904.98;32229 B11904.123;32437 B11904.100;33395 B11904.124;33695 B11904.102;38505 B11904.125;38622 B11904.104;39448 B11904.126;39630 B11904.106;39161 B11904.127;40923 B11904.153;41198 B11904.128;41289 B11904.110;40373 B11904.129;41512 B11904.112;41700 B11904.130;41805 B11904.114"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09855 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-45499) 8388608, degreeTerms% "09855 1;09859 -1;19535 -1;20283 -1;21106 -1;21195 -1;28322 -1;28786 -1;31418 -1;31550 -1;32174 -1;32389 -1;33353 -1;33617 -1;38455 -1;38555 -1;39201 -1;39370 -1;29122 -1;29831 -1;33395 -1;33695 -1;37250 -1;37394 -1;39448 -1;39630 -1;40961 -1;41015 -1;41198 -1;41289 -1;41558 -1;41607 -1;41700 -1;41805 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09859 B11904.82;19535 B11904.131;20283 B11904.85;21106 B11904.116;21195 B11904.86;28322 B11904.132;28786 B11904.89;31418 B11904.118;31550 B11904.90;32174 B11904.133;32389 B11904.93;33353 B11904.120;33617 B11904.94;38455 B11904.134;38555 B11904.97;39201 B11904.122;39370 B11904.98;29122 B11904.135;29831 B11904.152;33395 B11904.124;33695 B11904.102;37250 B11904.136;37394 B11904.146;39448 B11904.126;39630 B11904.106;40961 B11904.148;41015 B11904.109;41198 B11904.128;41289 B11904.110;41558 B11904.138;41607 B11904.113;41700 B11904.130;41805 B11904.114"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09855 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (208533) 33554432, degreeTerms% "09855 1;09858 -1;22226 -1;24931 -1;27744 -1;28720 -1;28322 -1;28786 -1;31418 -1;31550 -1;23689 -1;32708 -1;33172 -1;37139 -1;38455 -1;38555 -1;39201 -1;39370 -1;28654 -1;34961 -1;38505 -1;38622 -1;37250 -1;37394 -1;39448 -1;39630 -1;33518 -1;39267 -1;40373 -1;41512 -1;41558 -1;41607 -1;41700 -1;41805 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09858 B11904.82;22226 B11904.139;24931 B11904.87;27744 B11904.117;28720 B11904.88;28322 B11904.132;28786 B11904.89;31418 B11904.118;31550 B11904.90;23689 B11904.140;32708 B11904.95;33172 B11904.121;37139 B11904.96;38455 B11904.134;38555 B11904.97;39201 B11904.122;39370 B11904.98;28654 B11904.141;34961 B11904.103;38505 B11904.125;38622 B11904.104;37250 B11904.136;37394 B11904.146;39448 B11904.126;39630 B11904.106;33518 B11904.142;39267 B11904.111;40373 B11904.129;41512 B11904.112;41558 B11904.138;41607 B11904.113;41700 B11904.130;41805 B11904.114"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09855 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-542389) 67108864, degreeTerms% "09855 1;09857 -1;22733 -1;27574 -1;27862 -1;29775 -1;32174 -1;32389 -1;33353 -1;33617 -1;23689 -1;32708 -1;33172 -1;37139 -1;38455 -1;38555 -1;39201 -1;39370 -1;31391 -1;38796 -1;39161 -1;40923 -1;40961 -1;41015 -1;41198 -1;41289 -1;33518 -1;39267 -1;40373 -1;41512 -1;41558 -1;41607 -1;41700 -1;41805 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09857 B11904.82;22733 B11904.143;27574 B11904.91;27862 B11904.119;29775 B11904.92;32174 B11904.133;32389 B11904.93;33353 B11904.120;33617 B11904.94;23689 B11904.140;32708 B11904.95;33172 B11904.121;37139 B11904.96;38455 B11904.134;38555 B11904.97;39201 B11904.122;39370 B11904.98;31391 B11904.144;38796 B11904.147;39161 B11904.127;40923 B11904.153;40961 B11904.148;41015 B11904.109;41198 B11904.128;41289 B11904.110;33518 B11904.142;39267 B11904.111;40373 B11904.129;41512 B11904.112;41558 B11904.138;41607 B11904.113;41700 B11904.130;41805 B11904.114"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09855 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-154473) 33554432, degreeTerms% "09855 1;09856 -1;26006 -1;27645 -1;32229 -1;32437 -1;29122 -1;29831 -1;33395 -1;33695 -1;28654 -1;34961 -1;38505 -1;38622 -1;37250 -1;37394 -1;39448 -1;39630 -1;31391 -1;38796 -1;39161 -1;40923 -1;40961 -1;41015 -1;41198 -1;41289 -1;33518 -1;39267 -1;40373 -1;41512 -1;41558 -1;41607 -1;41700 -1;41805 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09856 B11904.82;26006 B11904.145;27645 B11904.99;32229 B11904.123;32437 B11904.100;29122 B11904.135;29831 B11904.152;33395 B11904.124;33695 B11904.102;28654 B11904.141;34961 B11904.103;38505 B11904.125;38622 B11904.104;37250 B11904.136;37394 B11904.146;39448 B11904.126;39630 B11904.106;31391 B11904.144;38796 B11904.147;39161 B11904.127;40923 B11904.153;40961 B11904.148;41015 B11904.109;41198 B11904.128;41289 B11904.110;33518 B11904.142;39267 B11904.111;40373 B11904.129;41512 B11904.112;41558 B11904.138;41607 B11904.113;41700 B11904.130;41805 B11904.114"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09862 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (292271) 67108864, degreeTerms% "09862 1;09868 -1;18308 -1;20245 -1;20285 -1;21197 -1;24933 -1;28722 -1;28789 -1;31552 -1;27557 -1;29766 -1;32381 -1;33608 -1;32712 -1;37140 -1;38556 -1;39371 -1;27647 -1;32438 -1;29833 -1;33696 -1;34963 -1;38624 -1;37398 -1;39632 -1;38799 -1;40924 -1;41017 -1;41290 -1;39271 -1;41513 -1;41609 -1;41806 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09868 B11904.82;18308 B11904.83;20245 B11904.84;20285 B11904.85;21197 B11904.86;24933 B11904.87;28722 B11904.88;28789 B11904.89;31552 B11904.90;27557 B11904.91;29766 B11904.92;32381 B11904.93;33608 B11904.94;32712 B11904.95;37140 B11904.96;38556 B11904.97;39371 B11904.98;27647 B11904.99;32438 B11904.100;29833 B11904.152;33696 B11904.102;34963 B11904.103;38624 B11904.104;37398 B11904.146;39632 B11904.106;38799 B11904.147;40924 B11904.108;41017 B11904.109;41290 B11904.110;39271 B11904.111;41513 B11904.112;41609 B11904.113;41806 B11904.114"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09862 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (671389) 67108864, degreeTerms% "09862 1;09867 -1;19084 -1;20245 -1;21107 -1;21197 -1;27745 -1;28722 -1;31419 -1;31552 -1;27850 -1;29766 -1;33344 -1;33608 -1;33175 -1;37140 -1;39202 -1;39371 -1;32230 -1;32438 -1;33396 -1;33696 -1;38507 -1;38624 -1;39450 -1;39632 -1;39127 -1;40924 -1;41199 -1;41290 -1;40376 -1;41513 -1;41701 -1;41806 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09867 B11904.82;19084 B11904.115;20245 B11904.84;21107 B11904.116;21197 B11904.86;27745 B11904.117;28722 B11904.88;31419 B11904.118;31552 B11904.90;27850 B11904.119;29766 B11904.92;33344 B11904.120;33608 B11904.94;33175 B11904.121;37140 B11904.96;39202 B11904.122;39371 B11904.98;32230 B11904.123;32438 B11904.100;33396 B11904.124;33696 B11904.102;38507 B11904.125;38624 B11904.104;39450 B11904.126;39632 B11904.106;39127 B11904.127;40924 B11904.108;41199 B11904.128;41290 B11904.110;40376 B11904.129;41513 B11904.112;41701 B11904.130;41806 B11904.114"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09862 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-107799) 33554432, degreeTerms% "09862 1;09866 -1;19537 -1;20285 -1;21107 -1;21197 -1;28324 -1;28789 -1;31419 -1;31552 -1;32166 -1;32381 -1;33344 -1;33608 -1;38456 -1;38556 -1;39202 -1;39371 -1;29123 -1;29833 -1;33396 -1;33696 -1;37253 -1;37398 -1;39450 -1;39632 -1;40963 -1;41017 -1;41199 -1;41290 -1;41560 -1;41609 -1;41701 -1;41806 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09866 B11904.82;19537 B11904.131;20285 B11904.85;21107 B11904.116;21197 B11904.86;28324 B11904.132;28789 B11904.89;31419 B11904.118;31552 B11904.90;32166 B11904.133;32381 B11904.93;33344 B11904.120;33608 B11904.94;38456 B11904.134;38556 B11904.97;39202 B11904.122;39371 B11904.98;29123 B11904.135;29833 B11904.152;33396 B11904.124;33696 B11904.102;37253 B11904.136;37398 B11904.146;39450 B11904.126;39632 B11904.106;40963 B11904.148;41017 B11904.109;41199 B11904.128;41290 B11904.110;41560 B11904.138;41609 B11904.113;41701 B11904.130;41806 B11904.114"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09862 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-993291) 67108864, degreeTerms% "09862 1;09865 -1;22230 -1;24933 -1;27745 -1;28722 -1;28324 -1;28789 -1;31419 -1;31552 -1;23692 -1;32712 -1;33175 -1;37140 -1;38456 -1;38556 -1;39202 -1;39371 -1;28661 -1;34963 -1;38507 -1;38624 -1;37253 -1;37398 -1;39450 -1;39632 -1;33522 -1;39271 -1;40376 -1;41513 -1;41560 -1;41609 -1;41701 -1;41806 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09865 B11904.82;22230 B11904.139;24933 B11904.87;27745 B11904.117;28722 B11904.88;28324 B11904.132;28789 B11904.89;31419 B11904.118;31552 B11904.90;23692 B11904.140;32712 B11904.95;33175 B11904.121;37140 B11904.96;38456 B11904.134;38556 B11904.97;39202 B11904.122;39371 B11904.98;28661 B11904.141;34963 B11904.103;38507 B11904.125;38624 B11904.104;37253 B11904.136;37398 B11904.146;39450 B11904.126;39632 B11904.106;33522 B11904.142;39271 B11904.111;40376 B11904.129;41513 B11904.112;41560 B11904.138;41609 B11904.113;41701 B11904.130;41806 B11904.114"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09862 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2553465) 67108864, degreeTerms% "09862 1;09864 -1;22712 -1;27557 -1;27850 -1;29766 -1;32166 -1;32381 -1;33344 -1;33608 -1;23692 -1;32712 -1;33175 -1;37140 -1;38456 -1;38556 -1;39202 -1;39371 -1;31378 -1;38799 -1;39127 -1;40924 -1;40963 -1;41017 -1;41199 -1;41290 -1;33522 -1;39271 -1;40376 -1;41513 -1;41560 -1;41609 -1;41701 -1;41806 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09864 B11904.82;22712 B11904.143;27557 B11904.91;27850 B11904.119;29766 B11904.92;32166 B11904.133;32381 B11904.93;33344 B11904.120;33608 B11904.94;23692 B11904.140;32712 B11904.95;33175 B11904.121;37140 B11904.96;38456 B11904.134;38556 B11904.97;39202 B11904.122;39371 B11904.98;31378 B11904.144;38799 B11904.147;39127 B11904.127;40924 B11904.108;40963 B11904.148;41017 B11904.109;41199 B11904.128;41290 B11904.110;33522 B11904.142;39271 B11904.111;40376 B11904.129;41513 B11904.112;41560 B11904.138;41609 B11904.113;41701 B11904.130;41806 B11904.114"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09862 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1114403) 33554432, degreeTerms% "09862 1;09863 -1;26007 -1;27647 -1;32230 -1;32438 -1;29123 -1;29833 -1;33396 -1;33696 -1;28661 -1;34963 -1;38507 -1;38624 -1;37253 -1;37398 -1;39450 -1;39632 -1;31378 -1;38799 -1;39127 -1;40924 -1;40963 -1;41017 -1;41199 -1;41290 -1;33522 -1;39271 -1;40376 -1;41513 -1;41560 -1;41609 -1;41701 -1;41806 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09863 B11904.82;26007 B11904.145;27647 B11904.99;32230 B11904.123;32438 B11904.100;29123 B11904.135;29833 B11904.152;33396 B11904.124;33696 B11904.102;28661 B11904.141;34963 B11904.103;38507 B11904.125;38624 B11904.104;37253 B11904.136;37398 B11904.146;39450 B11904.126;39632 B11904.106;31378 B11904.144;38799 B11904.147;39127 B11904.127;40924 B11904.108;40963 B11904.148;41017 B11904.109;41199 B11904.128;41290 B11904.110;33522 B11904.142;39271 B11904.111;40376 B11904.129;41513 B11904.112;41560 B11904.138;41609 B11904.113;41701 B11904.130;41806 B11904.114"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09869 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (7079) 67108864, degreeTerms% "09869 1;09875 -1;18309 -1;20246 -1;20284 -1;21198 -1;24934 -1;28723 -1;28788 -1;31553 -1;27575 -1;29777 -1;32390 -1;33618 -1;32716 -1;37142 -1;38557 -1;39372 -1;27636 -1;32429 -1;29822 -1;33686 -1;34962 -1;38623 -1;37395 -1;39631 -1;38802 -1;40925 -1;41016 -1;41291 -1;39274 -1;41514 -1;41608 -1;41807 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09875 B11904.82;18309 B11904.83;20246 B11904.84;20284 B11904.85;21198 B11904.86;24934 B11904.87;28723 B11904.88;28788 B11904.89;31553 B11904.90;27575 B11904.91;29777 B11904.92;32390 B11904.93;33618 B11904.94;32716 B11904.95;37142 B11904.96;38557 B11904.97;39372 B11904.98;27636 B11904.99;32429 B11904.100;29822 B11904.152;33686 B11904.102;34962 B11904.103;38623 B11904.104;37395 B11904.146;39631 B11904.106;38802 B11904.147;40925 B11904.153;41016 B11904.109;41291 B11904.110;39274 B11904.111;41514 B11904.112;41608 B11904.113;41807 B11904.114"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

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

end EN.Certificate.ReplayDegreeRows.Rows11984
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12000

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09869 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-352531) 33554432, degreeTerms% "09869 1;09874 -1;19085 -1;20246 -1;21108 -1;21198 -1;27746 -1;28723 -1;31420 -1;31553 -1;27863 -1;29777 -1;33354 -1;33618 -1;33181 -1;37142 -1;39203 -1;39372 -1;32221 -1;32429 -1;33386 -1;33686 -1;38506 -1;38623 -1;39449 -1;39631 -1;39166 -1;40925 -1;41200 -1;41291 -1;40382 -1;41514 -1;41702 -1;41807 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09874 B11904.82;19085 B11904.115;20246 B11904.84;21108 B11904.116;21198 B11904.86;27746 B11904.117;28723 B11904.88;31420 B11904.118;31553 B11904.90;27863 B11904.119;29777 B11904.92;33354 B11904.120;33618 B11904.94;33181 B11904.121;37142 B11904.96;39203 B11904.122;39372 B11904.98;32221 B11904.123;32429 B11904.100;33386 B11904.124;33686 B11904.102;38506 B11904.125;38623 B11904.104;39449 B11904.126;39631 B11904.106;39166 B11904.127;40925 B11904.153;41200 B11904.128;41291 B11904.110;40382 B11904.129;41514 B11904.112;41702 B11904.130;41807 B11904.114"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09869 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-350209) 16777216, degreeTerms% "09869 1;09873 -1;19536 -1;20284 -1;21108 -1;21198 -1;28323 -1;28788 -1;31420 -1;31553 -1;32175 -1;32390 -1;33354 -1;33618 -1;38457 -1;38557 -1;39203 -1;39372 -1;29111 -1;29822 -1;33386 -1;33686 -1;37251 -1;37395 -1;39449 -1;39631 -1;40962 -1;41016 -1;41200 -1;41291 -1;41559 -1;41608 -1;41702 -1;41807 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09873 B11904.82;19536 B11904.131;20284 B11904.85;21108 B11904.116;21198 B11904.86;28323 B11904.132;28788 B11904.89;31420 B11904.118;31553 B11904.90;32175 B11904.133;32390 B11904.93;33354 B11904.120;33618 B11904.94;38457 B11904.134;38557 B11904.97;39203 B11904.122;39372 B11904.98;29111 B11904.135;29822 B11904.152;33386 B11904.124;33686 B11904.102;37251 B11904.136;37395 B11904.146;39449 B11904.126;39631 B11904.106;40962 B11904.137;41016 B11904.109;41200 B11904.128;41291 B11904.110;41559 B11904.138;41608 B11904.113;41702 B11904.130;41807 B11904.114"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09869 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1146193) 33554432, degreeTerms% "09869 1;09872 -1;22233 -1;24934 -1;27746 -1;28723 -1;28323 -1;28788 -1;31420 -1;31553 -1;23695 -1;32716 -1;33181 -1;37142 -1;38457 -1;38557 -1;39203 -1;39372 -1;28658 -1;34962 -1;38506 -1;38623 -1;37251 -1;37395 -1;39449 -1;39631 -1;33525 -1;39274 -1;40382 -1;41514 -1;41559 -1;41608 -1;41702 -1;41807 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09872 B11904.82;22233 B11904.139;24934 B11904.87;27746 B11904.117;28723 B11904.88;28323 B11904.132;28788 B11904.89;31420 B11904.118;31553 B11904.90;23695 B11904.140;32716 B11904.95;33181 B11904.121;37142 B11904.96;38457 B11904.134;38557 B11904.97;39203 B11904.122;39372 B11904.98;28658 B11904.141;34962 B11904.103;38506 B11904.125;38623 B11904.104;37251 B11904.136;37395 B11904.146;39449 B11904.126;39631 B11904.106;33525 B11904.142;39274 B11904.111;40382 B11904.129;41514 B11904.112;41559 B11904.138;41608 B11904.113;41702 B11904.130;41807 B11904.114"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09869 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2455621) 67108864, degreeTerms% "09869 1;09871 -1;22737 -1;27575 -1;27863 -1;29777 -1;32175 -1;32390 -1;33354 -1;33618 -1;23695 -1;32716 -1;33181 -1;37142 -1;38457 -1;38557 -1;39203 -1;39372 -1;31394 -1;38802 -1;39166 -1;40925 -1;40962 -1;41016 -1;41200 -1;41291 -1;33525 -1;39274 -1;40382 -1;41514 -1;41559 -1;41608 -1;41702 -1;41807 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09871 B11904.82;22737 B11904.143;27575 B11904.91;27863 B11904.119;29777 B11904.92;32175 B11904.133;32390 B11904.93;33354 B11904.120;33618 B11904.94;23695 B11904.140;32716 B11904.95;33181 B11904.121;37142 B11904.96;38457 B11904.134;38557 B11904.97;39203 B11904.122;39372 B11904.98;31394 B11904.144;38802 B11904.147;39166 B11904.127;40925 B11904.153;40962 B11904.137;41016 B11904.109;41200 B11904.128;41291 B11904.110;33525 B11904.142;39274 B11904.111;40382 B11904.129;41514 B11904.112;41559 B11904.138;41608 B11904.113;41702 B11904.130;41807 B11904.114"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09869 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3761363) 67108864, degreeTerms% "09869 1;09870 -1;25985 -1;27636 -1;32221 -1;32429 -1;29111 -1;29822 -1;33386 -1;33686 -1;28658 -1;34962 -1;38506 -1;38623 -1;37251 -1;37395 -1;39449 -1;39631 -1;31394 -1;38802 -1;39166 -1;40925 -1;40962 -1;41016 -1;41200 -1;41291 -1;33525 -1;39274 -1;40382 -1;41514 -1;41559 -1;41608 -1;41702 -1;41807 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09870 B11904.82;25985 B11904.145;27636 B11904.99;32221 B11904.123;32429 B11904.100;29111 B11904.135;29822 B11904.152;33386 B11904.124;33686 B11904.102;28658 B11904.141;34962 B11904.103;38506 B11904.125;38623 B11904.104;37251 B11904.136;37395 B11904.146;39449 B11904.126;39631 B11904.106;31394 B11904.144;38802 B11904.147;39166 B11904.127;40925 B11904.153;40962 B11904.137;41016 B11904.109;41200 B11904.128;41291 B11904.110;33525 B11904.142;39274 B11904.111;40382 B11904.129;41514 B11904.112;41559 B11904.138;41608 B11904.113;41702 B11904.130;41807 B11904.114"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09876 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (48369) 33554432, degreeTerms% "09876 1;09882 -1;18311 -1;20247 -1;20288 -1;21199 -1;24936 -1;28724 -1;28793 -1;31554 -1;27579 -1;29778 -1;32391 -1;33620 -1;32709 -1;37143 -1;38558 -1;39374 -1;27653 -1;32442 -1;29839 -1;33702 -1;34966 -1;38628 -1;37403 -1;39639 -1;38797 -1;40929 -1;41023 -1;41296 -1;39269 -1;41518 -1;41615 -1;41808 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09882 B11904.82;18311 B11904.83;20247 B11904.84;20288 B11904.85;21199 B11904.86;24936 B11904.87;28724 B11904.88;28793 B11904.89;31554 B11904.90;27579 B11904.91;29778 B11904.92;32391 B11904.93;33620 B11904.94;32709 B11904.95;37143 B11904.96;38558 B11904.97;39374 B11904.98;27653 B11904.99;32442 B11904.100;29839 B11904.152;33702 B11904.102;34966 B11904.103;38628 B11904.104;37403 B11904.146;39639 B11904.106;38797 B11904.147;40929 B11904.153;41023 B11904.109;41296 B11904.110;39269 B11904.111;41518 B11904.112;41615 B11904.113;41808 B11904.114"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09876 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2536817) 67108864, degreeTerms% "09876 1;09881 -1;19065 -1;20247 -1;21109 -1;21199 -1;27730 -1;28724 -1;31421 -1;31554 -1;27829 -1;29778 -1;33355 -1;33620 -1;33162 -1;37143 -1;39205 -1;39374 -1;32235 -1;32442 -1;33402 -1;33702 -1;38495 -1;38628 -1;39457 -1;39639 -1;39154 -1;40929 -1;41205 -1;41296 -1;40366 -1;41518 -1;41703 -1;41808 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09881 B11904.82;19065 B11904.115;20247 B11904.84;21109 B11904.116;21199 B11904.86;27730 B11904.154;28724 B11904.88;31421 B11904.118;31554 B11904.90;27829 B11904.119;29778 B11904.92;33355 B11904.120;33620 B11904.94;33162 B11904.121;37143 B11904.96;39205 B11904.122;39374 B11904.98;32235 B11904.123;32442 B11904.100;33402 B11904.124;33702 B11904.102;38495 B11904.155;38628 B11904.104;39457 B11904.126;39639 B11904.106;39154 B11904.127;40929 B11904.153;41205 B11904.128;41296 B11904.110;40366 B11904.129;41518 B11904.112;41703 B11904.130;41808 B11904.114"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09876 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1428357) 67108864, degreeTerms% "09876 1;09880 -1;19538 -1;20288 -1;21109 -1;21199 -1;28328 -1;28793 -1;31421 -1;31554 -1;32176 -1;32391 -1;33355 -1;33620 -1;38458 -1;38558 -1;39205 -1;39374 -1;29126 -1;29839 -1;33402 -1;33702 -1;37258 -1;37403 -1;39457 -1;39639 -1;40969 -1;41023 -1;41205 -1;41296 -1;41566 -1;41615 -1;41703 -1;41808 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09880 B11904.82;19538 B11904.131;20288 B11904.85;21109 B11904.116;21199 B11904.86;28328 B11904.132;28793 B11904.89;31421 B11904.118;31554 B11904.90;32176 B11904.133;32391 B11904.93;33355 B11904.120;33620 B11904.94;38458 B11904.134;38558 B11904.97;39205 B11904.122;39374 B11904.98;29126 B11904.135;29839 B11904.152;33402 B11904.124;33702 B11904.102;37258 B11904.136;37403 B11904.146;39457 B11904.126;39639 B11904.106;40969 B11904.148;41023 B11904.109;41205 B11904.128;41296 B11904.110;41566 B11904.138;41615 B11904.113;41703 B11904.130;41808 B11904.114"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09876 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1208421) 67108864, degreeTerms% "09876 1;09879 -1;22227 -1;24936 -1;27730 -1;28724 -1;28328 -1;28793 -1;31421 -1;31554 -1;23690 -1;32709 -1;33162 -1;37143 -1;38458 -1;38558 -1;39205 -1;39374 -1;28655 -1;34966 -1;38495 -1;38628 -1;37258 -1;37403 -1;39457 -1;39639 -1;33519 -1;39269 -1;40366 -1;41518 -1;41566 -1;41615 -1;41703 -1;41808 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09879 B11904.82;22227 B11904.139;24936 B11904.87;27730 B11904.154;28724 B11904.88;28328 B11904.132;28793 B11904.89;31421 B11904.118;31554 B11904.90;23690 B11904.140;32709 B11904.95;33162 B11904.121;37143 B11904.96;38458 B11904.134;38558 B11904.97;39205 B11904.122;39374 B11904.98;28655 B11904.141;34966 B11904.103;38495 B11904.155;38628 B11904.104;37258 B11904.136;37403 B11904.146;39457 B11904.126;39639 B11904.106;33519 B11904.142;39269 B11904.111;40366 B11904.129;41518 B11904.112;41566 B11904.138;41615 B11904.113;41703 B11904.130;41808 B11904.114"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09876 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-889519) 16777216, degreeTerms% "09876 1;09878 -1;22734 -1;27579 -1;27829 -1;29778 -1;32176 -1;32391 -1;33355 -1;33620 -1;23690 -1;32709 -1;33162 -1;37143 -1;38458 -1;38558 -1;39205 -1;39374 -1;31392 -1;38797 -1;39154 -1;40929 -1;40969 -1;41023 -1;41205 -1;41296 -1;33519 -1;39269 -1;40366 -1;41518 -1;41566 -1;41615 -1;41703 -1;41808 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09878 B11904.82;22734 B11904.143;27579 B11904.91;27829 B11904.119;29778 B11904.92;32176 B11904.133;32391 B11904.93;33355 B11904.120;33620 B11904.94;23690 B11904.140;32709 B11904.95;33162 B11904.121;37143 B11904.96;38458 B11904.134;38558 B11904.97;39205 B11904.122;39374 B11904.98;31392 B11904.144;38797 B11904.147;39154 B11904.127;40929 B11904.153;40969 B11904.148;41023 B11904.109;41205 B11904.128;41296 B11904.110;33519 B11904.142;39269 B11904.111;40366 B11904.129;41518 B11904.112;41566 B11904.138;41615 B11904.113;41703 B11904.130;41808 B11904.114"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09876 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3229811) 67108864, degreeTerms% "09876 1;09877 -1;26010 -1;27653 -1;32235 -1;32442 -1;29126 -1;29839 -1;33402 -1;33702 -1;28655 -1;34966 -1;38495 -1;38628 -1;37258 -1;37403 -1;39457 -1;39639 -1;31392 -1;38797 -1;39154 -1;40929 -1;40969 -1;41023 -1;41205 -1;41296 -1;33519 -1;39269 -1;40366 -1;41518 -1;41566 -1;41615 -1;41703 -1;41808 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09877 B11904.82;26010 B11904.145;27653 B11904.99;32235 B11904.123;32442 B11904.100;29126 B11904.135;29839 B11904.152;33402 B11904.124;33702 B11904.102;28655 B11904.141;34966 B11904.103;38495 B11904.155;38628 B11904.104;37258 B11904.136;37403 B11904.146;39457 B11904.126;39639 B11904.106;31392 B11904.144;38797 B11904.147;39154 B11904.127;40929 B11904.153;40969 B11904.148;41023 B11904.109;41205 B11904.128;41296 B11904.110;33519 B11904.142;39269 B11904.111;40366 B11904.129;41518 B11904.112;41566 B11904.138;41615 B11904.113;41703 B11904.130;41808 B11904.114"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09883 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (59949) 67108864, degreeTerms% "09883 1;09889 -1;18312 -1;20248 -1;20289 -1;21201 -1;24939 -1;28726 -1;28794 -1;31556 -1;27580 -1;29780 -1;32392 -1;33621 -1;32718 -1;37145 -1;38559 -1;39375 -1;27649 -1;32441 -1;29837 -1;33701 -1;34967 -1;38629 -1;37405 -1;39640 -1;38806 -1;40930 -1;41024 -1;41297 -1;39278 -1;41519 -1;41616 -1;41809 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09889 B11904.82;18312 B11904.83;20248 B11904.84;20289 B11904.85;21201 B11904.86;24939 B11904.87;28726 B11904.88;28794 B11904.89;31556 B11904.90;27580 B11904.91;29780 B11904.92;32392 B11904.93;33621 B11904.94;32718 B11904.95;37145 B11904.96;38559 B11904.97;39375 B11904.98;27649 B11904.99;32441 B11904.100;29837 B11904.152;33701 B11904.102;34967 B11904.103;38629 B11904.104;37405 B11904.146;39640 B11904.106;38806 B11904.147;40930 B11904.153;41024 B11904.109;41297 B11904.110;39278 B11904.111;41519 B11904.112;41616 B11904.113;41809 B11904.114"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09883 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1746313) 33554432, degreeTerms% "09883 1;09888 -1;19072 -1;20248 -1;21111 -1;21201 -1;27738 -1;28726 -1;31423 -1;31556 -1;27837 -1;29780 -1;33356 -1;33621 -1;33179 -1;37145 -1;39206 -1;39375 -1;32233 -1;32441 -1;33401 -1;33701 -1;38509 -1;38629 -1;39458 -1;39640 -1;39163 -1;40930 -1;41206 -1;41297 -1;40379 -1;41519 -1;41704 -1;41809 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09888 B11904.82;19072 B11904.115;20248 B11904.84;21111 B11904.116;21201 B11904.86;27738 B11904.154;28726 B11904.88;31423 B11904.118;31556 B11904.90;27837 B11904.119;29780 B11904.92;33356 B11904.120;33621 B11904.94;33179 B11904.121;37145 B11904.96;39206 B11904.122;39375 B11904.98;32233 B11904.123;32441 B11904.100;33401 B11904.124;33701 B11904.102;38509 B11904.155;38629 B11904.104;39458 B11904.126;39640 B11904.106;39163 B11904.127;40930 B11904.153;41206 B11904.128;41297 B11904.110;40379 B11904.129;41519 B11904.112;41704 B11904.130;41809 B11904.114"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09883 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-842477) 33554432, degreeTerms% "09883 1;09887 -1;19539 -1;20289 -1;21111 -1;21201 -1;28329 -1;28794 -1;31423 -1;31556 -1;32177 -1;32392 -1;33356 -1;33621 -1;38459 -1;38559 -1;39206 -1;39375 -1;29124 -1;29837 -1;33401 -1;33701 -1;37260 -1;37405 -1;39458 -1;39640 -1;40970 -1;41024 -1;41206 -1;41297 -1;41567 -1;41616 -1;41704 -1;41809 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09887 B11904.82;19539 B11904.131;20289 B11904.85;21111 B11904.116;21201 B11904.86;28329 B11904.132;28794 B11904.89;31423 B11904.118;31556 B11904.90;32177 B11904.133;32392 B11904.93;33356 B11904.120;33621 B11904.94;38459 B11904.134;38559 B11904.97;39206 B11904.122;39375 B11904.98;29124 B11904.135;29837 B11904.152;33401 B11904.124;33701 B11904.102;37260 B11904.136;37405 B11904.146;39458 B11904.126;39640 B11904.106;40970 B11904.148;41024 B11904.109;41206 B11904.128;41297 B11904.110;41567 B11904.138;41616 B11904.113;41704 B11904.130;41809 B11904.114"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09883 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1056073) 16777216, degreeTerms% "09883 1;09886 -1;22234 -1;24939 -1;27738 -1;28726 -1;28329 -1;28794 -1;31423 -1;31556 -1;23696 -1;32718 -1;33179 -1;37145 -1;38459 -1;38559 -1;39206 -1;39375 -1;28659 -1;34967 -1;38509 -1;38629 -1;37260 -1;37405 -1;39458 -1;39640 -1;33526 -1;39278 -1;40379 -1;41519 -1;41567 -1;41616 -1;41704 -1;41809 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09886 B11904.82;22234 B11904.139;24939 B11904.87;27738 B11904.154;28726 B11904.88;28329 B11904.132;28794 B11904.89;31423 B11904.118;31556 B11904.90;23696 B11904.140;32718 B11904.95;33179 B11904.121;37145 B11904.96;38459 B11904.134;38559 B11904.97;39206 B11904.122;39375 B11904.98;28659 B11904.141;34967 B11904.103;38509 B11904.155;38629 B11904.104;37260 B11904.136;37405 B11904.146;39458 B11904.126;39640 B11904.106;33526 B11904.142;39278 B11904.111;40379 B11904.129;41519 B11904.112;41567 B11904.138;41616 B11904.113;41704 B11904.130;41809 B11904.114"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09883 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-634789) 33554432, degreeTerms% "09883 1;09885 -1;22738 -1;27580 -1;27837 -1;29780 -1;32177 -1;32392 -1;33356 -1;33621 -1;23696 -1;32718 -1;33179 -1;37145 -1;38459 -1;38559 -1;39206 -1;39375 -1;31395 -1;38806 -1;39163 -1;40930 -1;40970 -1;41024 -1;41206 -1;41297 -1;33526 -1;39278 -1;40379 -1;41519 -1;41567 -1;41616 -1;41704 -1;41809 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09885 B11904.82;22738 B11904.143;27580 B11904.91;27837 B11904.119;29780 B11904.92;32177 B11904.133;32392 B11904.93;33356 B11904.120;33621 B11904.94;23696 B11904.140;32718 B11904.95;33179 B11904.121;37145 B11904.96;38459 B11904.134;38559 B11904.97;39206 B11904.122;39375 B11904.98;31395 B11904.144;38806 B11904.147;39163 B11904.127;40930 B11904.153;40970 B11904.148;41024 B11904.109;41206 B11904.128;41297 B11904.110;33526 B11904.142;39278 B11904.111;40379 B11904.129;41519 B11904.112;41567 B11904.138;41616 B11904.113;41704 B11904.130;41809 B11904.114"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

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

end EN.Certificate.ReplayDegreeRows.Rows12000
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12016

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09883 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1154183) 67108864, degreeTerms% "09883 1;09884 -1;25993 -1;27649 -1;32233 -1;32441 -1;29124 -1;29837 -1;33401 -1;33701 -1;28659 -1;34967 -1;38509 -1;38629 -1;37260 -1;37405 -1;39458 -1;39640 -1;31395 -1;38806 -1;39163 -1;40930 -1;40970 -1;41024 -1;41206 -1;41297 -1;33526 -1;39278 -1;40379 -1;41519 -1;41567 -1;41616 -1;41704 -1;41809 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09884 B11904.82;25993 B11904.145;27649 B11904.99;32233 B11904.123;32441 B11904.100;29124 B11904.135;29837 B11904.152;33401 B11904.124;33701 B11904.102;28659 B11904.141;34967 B11904.103;38509 B11904.155;38629 B11904.104;37260 B11904.136;37405 B11904.146;39458 B11904.126;39640 B11904.106;31395 B11904.144;38806 B11904.147;39163 B11904.127;40930 B11904.153;40970 B11904.148;41024 B11904.109;41206 B11904.128;41297 B11904.110;33526 B11904.142;39278 B11904.111;40379 B11904.129;41519 B11904.112;41567 B11904.138;41616 B11904.113;41704 B11904.130;41809 B11904.114"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09890 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2089585) 67108864, degreeTerms% "09890 1;09896 -1;18313 -1;20249 -1;20286 -1;21202 -1;24937 -1;28727 -1;28790 -1;31557 -1;27581 -1;29783 -1;32394 -1;33624 -1;32711 -1;37147 -1;38563 -1;39379 -1;27651 -1;32439 -1;29834 -1;33698 -1;34965 -1;38625 -1;37399 -1;39634 -1;38798 -1;40931 -1;41021 -1;41298 -1;39270 -1;41520 -1;41613 -1;41810 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09896 B11904.82;18313 B11904.83;20249 B11904.84;20286 B11904.85;21202 B11904.86;24937 B11904.87;28727 B11904.88;28790 B11904.89;31557 B11904.90;27581 B11904.91;29783 B11904.92;32394 B11904.93;33624 B11904.94;32711 B11904.95;37147 B11904.96;38563 B11904.97;39379 B11904.98;27651 B11904.99;32439 B11904.100;29834 B11904.152;33698 B11904.102;34965 B11904.103;38625 B11904.104;37399 B11904.146;39634 B11904.106;38798 B11904.147;40931 B11904.153;41021 B11904.109;41298 B11904.110;39270 B11904.111;41520 B11904.112;41613 B11904.113;41810 B11904.114"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09890 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-231131) 33554432, degreeTerms% "09890 1;09895 -1;19086 -1;20249 -1;21112 -1;21202 -1;27745 -1;28727 -1;31424 -1;31557 -1;27864 -1;29783 -1;33359 -1;33624 -1;33174 -1;37147 -1;39210 -1;39379 -1;32231 -1;32439 -1;33398 -1;33698 -1;38507 -1;38625 -1;39452 -1;39634 -1;39162 -1;40931 -1;41207 -1;41298 -1;40375 -1;41520 -1;41705 -1;41810 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09895 B11904.82;19086 B11904.115;20249 B11904.84;21112 B11904.116;21202 B11904.86;27745 B11904.154;28727 B11904.88;31424 B11904.118;31557 B11904.90;27864 B11904.119;29783 B11904.92;33359 B11904.120;33624 B11904.94;33174 B11904.121;37147 B11904.96;39210 B11904.122;39379 B11904.98;32231 B11904.123;32439 B11904.100;33398 B11904.124;33698 B11904.102;38507 B11904.155;38625 B11904.104;39452 B11904.126;39634 B11904.106;39162 B11904.127;40931 B11904.153;41207 B11904.128;41298 B11904.110;40375 B11904.129;41520 B11904.112;41705 B11904.130;41810 B11904.114"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09890 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1104947) 33554432, degreeTerms% "09890 1;09894 -1;19509 -1;20286 -1;21112 -1;21202 -1;28325 -1;28790 -1;31424 -1;31557 -1;32180 -1;32394 -1;33359 -1;33624 -1;38461 -1;38563 -1;39210 -1;39379 -1;29087 -1;29834 -1;33398 -1;33698 -1;37254 -1;37399 -1;39452 -1;39634 -1;40967 -1;41021 -1;41207 -1;41298 -1;41564 -1;41613 -1;41705 -1;41810 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09894 B11904.82;19509 B11904.131;20286 B11904.85;21112 B11904.116;21202 B11904.86;28325 B11904.132;28790 B11904.89;31424 B11904.118;31557 B11904.90;32180 B11904.133;32394 B11904.93;33359 B11904.120;33624 B11904.94;38461 B11904.134;38563 B11904.97;39210 B11904.122;39379 B11904.98;29087 B11904.135;29834 B11904.152;33398 B11904.124;33698 B11904.102;37254 B11904.136;37399 B11904.146;39452 B11904.126;39634 B11904.106;40967 B11904.148;41021 B11904.109;41207 B11904.128;41298 B11904.110;41564 B11904.138;41613 B11904.113;41705 B11904.130;41810 B11904.114"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09890 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-15537) 16777216, degreeTerms% "09890 1;09893 -1;22228 -1;24937 -1;27745 -1;28727 -1;28325 -1;28790 -1;31424 -1;31557 -1;23691 -1;32711 -1;33174 -1;37147 -1;38461 -1;38563 -1;39210 -1;39379 -1;28656 -1;34965 -1;38507 -1;38625 -1;37254 -1;37399 -1;39452 -1;39634 -1;33521 -1;39270 -1;40375 -1;41520 -1;41564 -1;41613 -1;41705 -1;41810 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09893 B11904.82;22228 B11904.139;24937 B11904.87;27745 B11904.154;28727 B11904.88;28325 B11904.132;28790 B11904.89;31424 B11904.118;31557 B11904.90;23691 B11904.140;32711 B11904.95;33174 B11904.121;37147 B11904.96;38461 B11904.134;38563 B11904.97;39210 B11904.122;39379 B11904.98;28656 B11904.141;34965 B11904.103;38507 B11904.155;38625 B11904.104;37254 B11904.136;37399 B11904.146;39452 B11904.126;39634 B11904.106;33521 B11904.142;39270 B11904.111;40375 B11904.129;41520 B11904.112;41564 B11904.138;41613 B11904.113;41705 B11904.130;41810 B11904.114"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09890 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-5198525) 67108864, degreeTerms% "09890 1;09892 -1;22735 -1;27581 -1;27864 -1;29783 -1;32180 -1;32394 -1;33359 -1;33624 -1;23691 -1;32711 -1;33174 -1;37147 -1;38461 -1;38563 -1;39210 -1;39379 -1;31393 -1;38798 -1;39162 -1;40931 -1;40967 -1;41021 -1;41207 -1;41298 -1;33521 -1;39270 -1;40375 -1;41520 -1;41564 -1;41613 -1;41705 -1;41810 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09892 B11904.82;22735 B11904.143;27581 B11904.91;27864 B11904.119;29783 B11904.92;32180 B11904.133;32394 B11904.93;33359 B11904.120;33624 B11904.94;23691 B11904.140;32711 B11904.95;33174 B11904.121;37147 B11904.96;38461 B11904.134;38563 B11904.97;39210 B11904.122;39379 B11904.98;31393 B11904.144;38798 B11904.147;39162 B11904.127;40931 B11904.153;40967 B11904.148;41021 B11904.109;41207 B11904.128;41298 B11904.110;33521 B11904.142;39270 B11904.111;40375 B11904.129;41520 B11904.112;41564 B11904.138;41613 B11904.113;41705 B11904.130;41810 B11904.114"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09890 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-642987) 33554432, degreeTerms% "09890 1;09891 -1;26009 -1;27651 -1;32231 -1;32439 -1;29087 -1;29834 -1;33398 -1;33698 -1;28656 -1;34965 -1;38507 -1;38625 -1;37254 -1;37399 -1;39452 -1;39634 -1;31393 -1;38798 -1;39162 -1;40931 -1;40967 -1;41021 -1;41207 -1;41298 -1;33521 -1;39270 -1;40375 -1;41520 -1;41564 -1;41613 -1;41705 -1;41810 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09891 B11904.82;26009 B11904.145;27651 B11904.99;32231 B11904.123;32439 B11904.100;29087 B11904.135;29834 B11904.152;33398 B11904.124;33698 B11904.102;28656 B11904.141;34965 B11904.103;38507 B11904.155;38625 B11904.104;37254 B11904.136;37399 B11904.146;39452 B11904.126;39634 B11904.106;31393 B11904.144;38798 B11904.147;39162 B11904.127;40931 B11904.153;40967 B11904.148;41021 B11904.109;41207 B11904.128;41298 B11904.110;33521 B11904.142;39270 B11904.111;40375 B11904.129;41520 B11904.112;41564 B11904.138;41613 B11904.113;41705 B11904.130;41810 B11904.114"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09897 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1096065) 33554432, degreeTerms% "09897 1;09903 -1;18314 -1;20250 -1;20287 -1;21204 -1;24940 -1;28728 -1;28792 -1;31559 -1;27577 -1;29781 -1;32393 -1;33623 -1;32714 -1;37149 -1;38564 -1;39380 -1;27652 -1;32440 -1;29836 -1;33699 -1;34968 -1;38626 -1;37401 -1;39635 -1;38801 -1;40932 -1;41022 -1;41299 -1;39273 -1;41521 -1;41614 -1;41811 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09903 B11904.82;18314 B11904.83;20250 B11904.84;20287 B11904.85;21204 B11904.86;24940 B11904.87;28728 B11904.88;28792 B11904.89;31559 B11904.90;27577 B11904.91;29781 B11904.92;32393 B11904.93;33623 B11904.94;32714 B11904.95;37149 B11904.96;38564 B11904.97;39380 B11904.98;27652 B11904.99;32440 B11904.100;29836 B11904.152;33699 B11904.102;34968 B11904.103;38626 B11904.104;37401 B11904.146;39635 B11904.106;38801 B11904.147;40932 B11904.153;41022 B11904.109;41299 B11904.110;39273 B11904.111;41521 B11904.112;41614 B11904.113;41811 B11904.114"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09897 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-875723) 16777216, degreeTerms% "09897 1;09902 -1;19087 -1;20250 -1;21114 -1;21204 -1;27747 -1;28728 -1;31426 -1;31559 -1;27855 -1;29781 -1;33358 -1;33623 -1;33177 -1;37149 -1;39211 -1;39380 -1;32232 -1;32440 -1;33399 -1;33699 -1;38508 -1;38626 -1;39453 -1;39635 -1;39146 -1;40932 -1;41208 -1;41299 -1;40378 -1;41521 -1;41706 -1;41811 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09902 B11904.82;19087 B11904.115;20250 B11904.84;21114 B11904.116;21204 B11904.86;27747 B11904.117;28728 B11904.88;31426 B11904.118;31559 B11904.90;27855 B11904.119;29781 B11904.92;33358 B11904.120;33623 B11904.94;33177 B11904.121;37149 B11904.96;39211 B11904.122;39380 B11904.98;32232 B11904.123;32440 B11904.100;33399 B11904.124;33699 B11904.102;38508 B11904.125;38626 B11904.104;39453 B11904.126;39635 B11904.106;39146 B11904.127;40932 B11904.153;41208 B11904.128;41299 B11904.110;40378 B11904.129;41521 B11904.112;41706 B11904.130;41811 B11904.114"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09897 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-34731) 2097152, degreeTerms% "09897 1;09901 -1;19517 -1;20287 -1;21114 -1;21204 -1;28327 -1;28792 -1;31426 -1;31559 -1;32178 -1;32393 -1;33358 -1;33623 -1;38462 -1;38564 -1;39211 -1;39380 -1;29104 -1;29836 -1;33399 -1;33699 -1;37256 -1;37401 -1;39453 -1;39635 -1;40968 -1;41022 -1;41208 -1;41299 -1;41565 -1;41614 -1;41706 -1;41811 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09901 B11904.82;19517 B11904.131;20287 B11904.85;21114 B11904.116;21204 B11904.86;28327 B11904.132;28792 B11904.89;31426 B11904.118;31559 B11904.90;32178 B11904.133;32393 B11904.93;33358 B11904.120;33623 B11904.94;38462 B11904.134;38564 B11904.97;39211 B11904.122;39380 B11904.98;29104 B11904.135;29836 B11904.152;33399 B11904.124;33699 B11904.102;37256 B11904.136;37401 B11904.146;39453 B11904.126;39635 B11904.106;40968 B11904.148;41022 B11904.109;41208 B11904.128;41299 B11904.110;41565 B11904.138;41614 B11904.113;41706 B11904.130;41811 B11904.114"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09897 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (457337) 33554432, degreeTerms% "09897 1;09900 -1;22231 -1;24940 -1;27747 -1;28728 -1;28327 -1;28792 -1;31426 -1;31559 -1;23693 -1;32714 -1;33177 -1;37149 -1;38462 -1;38564 -1;39211 -1;39380 -1;28662 -1;34968 -1;38508 -1;38626 -1;37256 -1;37401 -1;39453 -1;39635 -1;33524 -1;39273 -1;40378 -1;41521 -1;41565 -1;41614 -1;41706 -1;41811 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09900 B11904.82;22231 B11904.139;24940 B11904.87;27747 B11904.117;28728 B11904.88;28327 B11904.132;28792 B11904.89;31426 B11904.118;31559 B11904.90;23693 B11904.140;32714 B11904.95;33177 B11904.121;37149 B11904.96;38462 B11904.134;38564 B11904.97;39211 B11904.122;39380 B11904.98;28662 B11904.141;34968 B11904.103;38508 B11904.125;38626 B11904.104;37256 B11904.136;37401 B11904.146;39453 B11904.126;39635 B11904.106;33524 B11904.142;39273 B11904.111;40378 B11904.129;41521 B11904.112;41565 B11904.138;41614 B11904.113;41706 B11904.130;41811 B11904.114"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09897 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-4120201) 67108864, degreeTerms% "09897 1;09899 -1;22720 -1;27577 -1;27855 -1;29781 -1;32178 -1;32393 -1;33358 -1;33623 -1;23693 -1;32714 -1;33177 -1;37149 -1;38462 -1;38564 -1;39211 -1;39380 -1;31387 -1;38801 -1;39146 -1;40932 -1;40968 -1;41022 -1;41208 -1;41299 -1;33524 -1;39273 -1;40378 -1;41521 -1;41565 -1;41614 -1;41706 -1;41811 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09899 B11904.82;22720 B11904.143;27577 B11904.91;27855 B11904.119;29781 B11904.92;32178 B11904.133;32393 B11904.93;33358 B11904.120;33623 B11904.94;23693 B11904.140;32714 B11904.95;33177 B11904.121;37149 B11904.96;38462 B11904.134;38564 B11904.97;39211 B11904.122;39380 B11904.98;31387 B11904.149;38801 B11904.147;39146 B11904.127;40932 B11904.153;40968 B11904.148;41022 B11904.109;41208 B11904.128;41299 B11904.110;33524 B11904.142;39273 B11904.111;40378 B11904.129;41521 B11904.112;41565 B11904.138;41614 B11904.113;41706 B11904.130;41811 B11904.114"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09897 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-979567) 67108864, degreeTerms% "09897 1;09898 -1;26011 -1;27652 -1;32232 -1;32440 -1;29104 -1;29836 -1;33399 -1;33699 -1;28662 -1;34968 -1;38508 -1;38626 -1;37256 -1;37401 -1;39453 -1;39635 -1;31387 -1;38801 -1;39146 -1;40932 -1;40968 -1;41022 -1;41208 -1;41299 -1;33524 -1;39273 -1;40378 -1;41521 -1;41565 -1;41614 -1;41706 -1;41811 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09898 B11904.82;26011 B11904.145;27652 B11904.99;32232 B11904.123;32440 B11904.100;29104 B11904.135;29836 B11904.152;33399 B11904.124;33699 B11904.102;28662 B11904.141;34968 B11904.103;38508 B11904.125;38626 B11904.104;37256 B11904.136;37401 B11904.146;39453 B11904.126;39635 B11904.106;31387 B11904.149;38801 B11904.147;39146 B11904.127;40932 B11904.153;40968 B11904.148;41022 B11904.109;41208 B11904.128;41299 B11904.110;33524 B11904.142;39273 B11904.111;40378 B11904.129;41521 B11904.112;41565 B11904.138;41614 B11904.113;41706 B11904.130;41811 B11904.114"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09904 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1109815) 67108864, degreeTerms% "09904 1;09910 -1;18315 -1;20251 -1;20296 -1;21205 -1;24950 -1;28739 -1;28813 -1;31561 -1;27555 -1;29765 -1;32379 -1;33607 -1;32746 -1;37150 -1;38565 -1;39381 -1;27662 -1;32444 -1;29840 -1;33704 -1;34976 -1;38637 -1;37416 -1;39651 -1;38796 -1;40923 -1;41034 -1;41300 -1;39309 -1;41522 -1;41625 -1;41812 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09910 B11904.82;18315 B11904.83;20251 B11904.84;20296 B11904.85;21205 B11904.86;24950 B11904.87;28739 B11904.88;28813 B11904.89;31561 B11904.90;27555 B11904.91;29765 B11904.92;32379 B11904.93;33607 B11904.94;32746 B11904.95;37150 B11904.96;38565 B11904.97;39381 B11904.98;27662 B11904.99;32444 B11904.100;29840 B11904.101;33704 B11904.102;34976 B11904.103;38637 B11904.104;37416 B11904.146;39651 B11904.106;38796 B11904.107;40923 B11904.108;41034 B11904.109;41300 B11904.110;39309 B11904.111;41522 B11904.112;41625 B11904.113;41812 B11904.114"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09904 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-787097) 67108864, degreeTerms% "09904 1;09909 -1;19088 -1;20251 -1;21115 -1;21205 -1;27748 -1;28739 -1;31428 -1;31561 -1;27847 -1;29765 -1;33343 -1;33607 -1;33199 -1;37150 -1;39212 -1;39381 -1;32237 -1;32444 -1;33404 -1;33704 -1;38519 -1;38637 -1;39469 -1;39651 -1;39123 -1;40923 -1;41209 -1;41300 -1;40390 -1;41522 -1;41707 -1;41812 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09909 B11904.82;19088 B11904.115;20251 B11904.84;21115 B11904.116;21205 B11904.86;27748 B11904.117;28739 B11904.88;31428 B11904.118;31561 B11904.90;27847 B11904.119;29765 B11904.92;33343 B11904.120;33607 B11904.94;33199 B11904.121;37150 B11904.96;39212 B11904.122;39381 B11904.98;32237 B11904.123;32444 B11904.100;33404 B11904.124;33704 B11904.102;38519 B11904.125;38637 B11904.104;39469 B11904.126;39651 B11904.106;39123 B11904.127;40923 B11904.108;41209 B11904.128;41300 B11904.110;40390 B11904.129;41522 B11904.112;41707 B11904.130;41812 B11904.114"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1885, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09904 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-498277) 33554432, degreeTerms% "09904 1;09908 -1;19544 -1;20296 -1;21115 -1;21205 -1;28339 -1;28813 -1;31428 -1;31561 -1;32165 -1;32379 -1;33343 -1;33607 -1;38463 -1;38565 -1;39212 -1;39381 -1;29127 -1;29840 -1;33404 -1;33704 -1;37280 -1;37416 -1;39469 -1;39651 -1;40971 -1;41034 -1;41209 -1;41300 -1;41576 -1;41625 -1;41707 -1;41812 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09908 B11904.82;19544 B11904.131;20296 B11904.85;21115 B11904.116;21205 B11904.86;28339 B11904.132;28813 B11904.89;31428 B11904.118;31561 B11904.90;32165 B11904.133;32379 B11904.93;33343 B11904.120;33607 B11904.94;38463 B11904.134;38565 B11904.97;39212 B11904.122;39381 B11904.98;29127 B11904.135;29840 B11904.101;33404 B11904.124;33704 B11904.102;37280 B11904.136;37416 B11904.146;39469 B11904.126;39651 B11904.106;40971 B11904.137;41034 B11904.109;41209 B11904.128;41300 B11904.110;41576 B11904.138;41625 B11904.113;41707 B11904.130;41812 B11904.114"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01885.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows12016
end
