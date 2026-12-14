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
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskMoves.Rows15360
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05941
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P024
public import ENReplay.Keys.P038
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P043
public import ENReplay.Keys.P045
public import ENReplay.Keys.P048
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P058
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P071
public import ENReplay.Keys.P072
public import ENReplay.Keys.P073
public import ENReplay.Keys.P074

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows15488

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13208 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-568129) 67108864, degreeTerms% "13208 1;13210 -1;26821 -1;28871 -1;31785 -1;33769 -1;32787 -1;35400 -1;39049 -1;39715 -1;38204 -1;38686 -1;39957 -1;40524 -1;43985 -1;44117 -1;44414 -1;44531 -1;39020 -1;41077 -1;45191 -1;45269 -1;41267 -1;41736 -1;45463 -1;45569 -1;45630 -1;45692 -1;45901 -1;45985 -1;45815 -1;46047 -1;46108 -1;46167 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13210 B15360.145;26821 B15360.146;28871 B15360.93;31785 B15360.123;33769 B15360.94;32787 B15360.138;35400 B15360.95;39049 B15360.124;39715 B15360.96;38204 B15360.147;38686 B15360.101;39957 B15360.127;40524 B15360.102;43985 B15360.140;44117 B15360.103;44414 B15360.128;44531 B15360.104;39020 B15360.148;41077 B15360.152;45191 B15360.131;45269 B15360.153;41267 B15360.142;41736 B15360.111;45463 B15360.132;45569 B15360.154;45630 B15360.149;45692 B15360.158;45901 B15360.135;45985 B15360.118;45815 B15360.144;46047 B15360.159;46108 B15360.136;46167 B15360.120"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13208 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-158157) 16777216, degreeTerms% "13208 1;13209 -1;30919 -1;32483 -1;43886 -1;44870 -1;32960 -1;35540 -1;44928 -1;45016 -1;39020 -2;41077 -2;45191 -2;45269 -2;41267 -2;41736 -2;45463 -2;45569 -2;45630 -1;45692 -1;45901 -1;45985 -1;45815 -1;46047 -1;46108 -1;46167 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13209 B15360.88;30919 B15360.150;32483 B15360.105;43886 B15360.129;44870 B15360.163;32960 B15360.141;35540 B15360.107;44928 B15360.162;45016 B15360.108;39020 B15360.148;41077 B15360.152;45191 B15360.131;45269 B15360.153;41267 B15360.142;41736 B15360.111;45463 B15360.132;45569 B15360.154;39020 B15360.151;41077 B15360.155;45191 B15360.133;45269 B15360.156;41267 B15360.143;41736 B15360.115;45463 B15360.134;45569 B15360.157;45630 B15360.149;45692 B15360.158;45901 B15360.135;45985 B15360.118;45815 B15360.144;46047 B15360.159;46108 B15360.136;46167 B15360.120"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13214 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-313407) 33554432, degreeTerms% "13214 1;13219 -1;22449 -1;23883 -1;25536 -1;33033 -1;28872 -2;33771 -2;35403 -2;39717 -2;38687 -1;40526 -1;44118 -1;44533 -1;32480 -1;44872 -1;35541 -1;45019 -1;41082 -2;45275 -2;41741 -2;45575 -2;45694 -1;45986 -1;46049 -1;46168 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13219 B15360.88;22449 B15360.89;23883 B15360.90;25536 B15360.91;33033 B15360.92;28872 B15360.93;33771 B15360.94;35403 B15360.95;39717 B15360.96;28872 B15360.97;33771 B15360.98;35403 B15360.99;39717 B15360.100;38687 B15360.101;40526 B15360.102;44118 B15360.103;44533 B15360.104;32480 B15360.105;44872 B15360.163;35541 B15360.107;45019 B15360.108;41082 B15360.152;45275 B15360.153;41741 B15360.111;45575 B15360.154;41082 B15360.155;45275 B15360.156;41741 B15360.115;45575 B15360.157;45694 B15360.158;45986 B15360.118;46049 B15360.159;46168 B15360.120"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13214 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-786473) 33554432, degreeTerms% "13214 1;13218 -1;23299 -1;23883 -1;31710 -1;33033 -1;31804 -2;33771 -2;39051 -2;39717 -2;39972 -1;40526 -1;44416 -1;44533 -1;43869 -1;44872 -1;44931 -1;45019 -1;45194 -2;45275 -2;45469 -2;45575 -2;45902 -1;45986 -1;46109 -1;46168 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13218 B15360.88;23299 B15360.121;23883 B15360.90;31710 B15360.164;33033 B15360.92;31804 B15360.123;33771 B15360.94;39051 B15360.124;39717 B15360.96;31804 B15360.125;33771 B15360.98;39051 B15360.126;39717 B15360.100;39972 B15360.127;40526 B15360.102;44416 B15360.128;44533 B15360.104;43869 B15360.129;44872 B15360.163;44931 B15360.162;45019 B15360.108;45194 B15360.131;45275 B15360.153;45469 B15360.132;45575 B15360.154;45194 B15360.133;45275 B15360.156;45469 B15360.134;45575 B15360.157;45902 B15360.135;45986 B15360.118;46109 B15360.136;46168 B15360.120"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13214 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-309127) 33554432, degreeTerms% "13214 1;13217 -1;24371 -1;25536 -1;31710 -1;33033 -1;32796 -2;35403 -2;39051 -2;39717 -2;43986 -1;44118 -1;44416 -1;44533 -1;32963 -1;35541 -1;44931 -1;45019 -1;41276 -2;41741 -2;45469 -2;45575 -2;45820 -1;46049 -1;46109 -1;46168 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13217 B15360.88;24371 B15360.137;25536 B15360.91;31710 B15360.164;33033 B15360.92;32796 B15360.138;35403 B15360.95;39051 B15360.124;39717 B15360.96;32796 B15360.139;35403 B15360.99;39051 B15360.126;39717 B15360.100;43986 B15360.140;44118 B15360.103;44416 B15360.128;44533 B15360.104;32963 B15360.141;35541 B15360.107;44931 B15360.162;45019 B15360.108;41276 B15360.142;41741 B15360.111;45469 B15360.132;45575 B15360.154;41276 B15360.143;41741 B15360.115;45469 B15360.134;45575 B15360.157;45820 B15360.144;46049 B15360.159;46109 B15360.136;46168 B15360.120"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13214 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3965) 1048576, degreeTerms% "13214 1;13216 -1;26822 -1;28872 -1;31804 -1;33771 -1;32796 -1;35403 -1;39051 -1;39717 -1;38205 -1;38687 -1;39972 -1;40526 -1;43986 -1;44118 -1;44416 -1;44533 -1;39006 -1;41082 -1;45194 -1;45275 -1;41276 -1;41741 -1;45469 -1;45575 -1;45632 -1;45694 -1;45902 -1;45986 -1;45820 -1;46049 -1;46109 -1;46168 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13216 B15360.145;26822 B15360.146;28872 B15360.93;31804 B15360.123;33771 B15360.94;32796 B15360.138;35403 B15360.95;39051 B15360.124;39717 B15360.96;38205 B15360.147;38687 B15360.101;39972 B15360.127;40526 B15360.102;43986 B15360.140;44118 B15360.103;44416 B15360.128;44533 B15360.104;39006 B15360.148;41082 B15360.152;45194 B15360.131;45275 B15360.153;41276 B15360.142;41741 B15360.111;45469 B15360.132;45575 B15360.154;45632 B15360.149;45694 B15360.158;45902 B15360.135;45986 B15360.118;45820 B15360.144;46049 B15360.159;46109 B15360.136;46168 B15360.120"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-3965) 1048576, degreeTerms% "13214 1;13216 -1;26822 -1;28872 -1;31804 -1;33771 -1;32796 -1;35403 -1;39051 -1;39717 -1;38205 -1;38687 -1;39972 -1;40526 -1;43986 -1;44118 -1;44416 -1;44533 -1;39006 -1;41082 -1;45194 -1;45275 -1;41276 -1;41741 -1;45469 -1;45575 -1;45632 -1;45694 -1;45902 -1;45986 -1;45820 -1;46049 -1;46109 -1;46168 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13214 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-533203) 67108864, degreeTerms% "13214 1;13215 -1;30902 -1;32480 -1;43869 -1;44872 -1;32963 -1;35541 -1;44931 -1;45019 -1;39006 -2;41082 -2;45194 -2;45275 -2;41276 -2;41741 -2;45469 -2;45575 -2;45632 -1;45694 -1;45902 -1;45986 -1;45820 -1;46049 -1;46109 -1;46168 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13215 B15360.88;30902 B15360.150;32480 B15360.105;43869 B15360.129;44872 B15360.163;32963 B15360.141;35541 B15360.107;44931 B15360.162;45019 B15360.108;39006 B15360.148;41082 B15360.152;45194 B15360.131;45275 B15360.153;41276 B15360.142;41741 B15360.111;45469 B15360.132;45575 B15360.154;39006 B15360.151;41082 B15360.155;45194 B15360.133;45275 B15360.156;41276 B15360.143;41741 B15360.115;45469 B15360.134;45575 B15360.157;45632 B15360.149;45694 B15360.158;45902 B15360.135;45986 B15360.118;45820 B15360.144;46049 B15360.159;46109 B15360.136;46168 B15360.120"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13220 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-795669) 67108864, degreeTerms% "13220 1;13226 -1;22450 -1;23884 -1;25534 -1;33034 -1;28868 -1;33772 -1;35399 -1;39718 -1;28873 -1;33775 -1;35401 -1;39720 -1;38689 -1;40528 -1;44119 -1;44535 -1;32482 -1;44869 -1;35539 -1;45015 -1;41076 -1;45268 -1;41734 -1;45567 -1;41078 -1;45270 -1;41737 -1;45570 -1;45691 -1;45987 -1;46046 -1;46169 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13226 B15360.88;22450 B15360.89;23884 B15360.90;25534 B15360.91;33034 B15360.92;28868 B15360.93;33772 B15360.94;35399 B15360.95;39718 B15360.96;28873 B15360.97;33775 B15360.98;35401 B15360.99;39720 B15360.100;38689 B15360.101;40528 B15360.102;44119 B15360.103;44535 B15360.104;32482 B15360.105;44869 B15360.163;35539 B15360.107;45015 B15360.108;41076 B15360.152;45268 B15360.153;41734 B15360.111;45567 B15360.154;41078 B15360.155;45270 B15360.156;41737 B15360.115;45570 B15360.157;45691 B15360.158;45987 B15360.118;46046 B15360.159;46169 B15360.120"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13220 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-725299) 67108864, degreeTerms% "13220 1;13225 -1;23313 -1;23884 -1;31717 -1;33034 -1;31822 -1;33772 -1;39052 -1;39718 -1;31825 -1;33775 -1;39054 -1;39720 -1;39989 -1;40528 -1;44418 -1;44535 -1;43910 -1;44869 -1;44927 -1;45015 -1;45188 -1;45268 -1;45461 -1;45567 -1;45192 -1;45270 -1;45464 -1;45570 -1;45903 -1;45987 -1;46110 -1;46169 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13225 B15360.88;23313 B15360.121;23884 B15360.90;31717 B15360.164;33034 B15360.92;31822 B15360.123;33772 B15360.94;39052 B15360.124;39718 B15360.96;31825 B15360.125;33775 B15360.98;39054 B15360.126;39720 B15360.100;39989 B15360.127;40528 B15360.102;44418 B15360.128;44535 B15360.104;43910 B15360.129;44869 B15360.163;44927 B15360.162;45015 B15360.108;45188 B15360.131;45268 B15360.153;45461 B15360.132;45567 B15360.154;45192 B15360.133;45270 B15360.156;45464 B15360.134;45570 B15360.157;45903 B15360.135;45987 B15360.118;46110 B15360.136;46169 B15360.120"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13220 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-318015) 33554432, degreeTerms% "13220 1;13224 -1;24366 -1;25534 -1;31717 -1;33034 -1;32775 -1;35399 -1;39052 -1;39718 -1;32788 -1;35401 -1;39054 -1;39720 -1;43987 -1;44119 -1;44418 -1;44535 -1;32959 -1;35539 -1;44927 -1;45015 -1;41265 -1;41734 -1;45461 -1;45567 -1;41268 -1;41737 -1;45464 -1;45570 -1;45814 -1;46046 -1;46110 -1;46169 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13224 B15360.88;24366 B15360.137;25534 B15360.91;31717 B15360.164;33034 B15360.92;32775 B15360.138;35399 B15360.95;39052 B15360.124;39718 B15360.96;32788 B15360.139;35401 B15360.99;39054 B15360.126;39720 B15360.100;43987 B15360.140;44119 B15360.103;44418 B15360.128;44535 B15360.104;32959 B15360.141;35539 B15360.107;44927 B15360.162;45015 B15360.108;41265 B15360.142;41734 B15360.111;45461 B15360.132;45567 B15360.154;41268 B15360.143;41737 B15360.115;45464 B15360.134;45570 B15360.157;45814 B15360.144;46046 B15360.159;46110 B15360.136;46169 B15360.120"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13220 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-140897) 16777216, degreeTerms% "13220 1;13223 -1;26788 -1;28868 -1;31822 -1;33772 -1;32775 -1;35399 -1;39052 -1;39718 -1;38207 -1;38689 -1;39989 -1;40528 -1;43987 -1;44119 -1;44418 -1;44535 -1;38972 -1;41076 -1;45188 -1;45268 -1;41265 -1;41734 -1;45461 -1;45567 -1;45629 -1;45691 -1;45903 -1;45987 -1;45814 -1;46046 -1;46110 -1;46169 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13223 B15360.88;26788 B15360.146;28868 B15360.93;31822 B15360.123;33772 B15360.94;32775 B15360.138;35399 B15360.95;39052 B15360.124;39718 B15360.96;38207 B15360.147;38689 B15360.101;39989 B15360.127;40528 B15360.102;43987 B15360.140;44119 B15360.103;44418 B15360.128;44535 B15360.104;38972 B15360.148;41076 B15360.152;45188 B15360.131;45268 B15360.153;41265 B15360.142;41734 B15360.111;45461 B15360.132;45567 B15360.154;45629 B15360.149;45691 B15360.158;45903 B15360.135;45987 B15360.118;45814 B15360.144;46046 B15360.159;46110 B15360.136;46169 B15360.120"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13220 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-896001) 67108864, degreeTerms% "13220 1;13222 -1;26823 -1;28873 -1;31825 -1;33775 -1;32788 -1;35401 -1;39054 -1;39720 -1;38207 -1;38689 -1;39989 -1;40528 -1;43987 -1;44119 -1;44418 -1;44535 -1;39021 -1;41078 -1;45192 -1;45270 -1;41268 -1;41737 -1;45464 -1;45570 -1;45629 -1;45691 -1;45903 -1;45987 -1;45814 -1;46046 -1;46110 -1;46169 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13222 B15360.88;26823 B15360.161;28873 B15360.97;31825 B15360.125;33775 B15360.98;32788 B15360.139;35401 B15360.99;39054 B15360.126;39720 B15360.100;38207 B15360.147;38689 B15360.101;39989 B15360.127;40528 B15360.102;43987 B15360.140;44119 B15360.103;44418 B15360.128;44535 B15360.104;39021 B15360.151;41078 B15360.155;45192 B15360.133;45270 B15360.156;41268 B15360.143;41737 B15360.115;45464 B15360.134;45570 B15360.157;45629 B15360.149;45691 B15360.158;45903 B15360.135;45987 B15360.118;45814 B15360.144;46046 B15360.159;46110 B15360.136;46169 B15360.120"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13220 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-573737) 33554432, degreeTerms% "13220 1;13221 -1;30918 -1;32482 -1;43910 -1;44869 -1;32959 -1;35539 -1;44927 -1;45015 -1;38972 -1;41076 -1;45188 -1;45268 -1;41265 -1;41734 -1;45461 -1;45567 -1;39021 -1;41078 -1;45192 -1;45270 -1;41268 -1;41737 -1;45464 -1;45570 -1;45629 -1;45691 -1;45903 -1;45987 -1;45814 -1;46046 -1;46110 -1;46169 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13221 B15360.88;30918 B15360.150;32482 B15360.105;43910 B15360.129;44869 B15360.163;32959 B15360.141;35539 B15360.107;44927 B15360.162;45015 B15360.108;38972 B15360.148;41076 B15360.152;45188 B15360.131;45268 B15360.153;41265 B15360.142;41734 B15360.111;45461 B15360.132;45567 B15360.154;39021 B15360.151;41078 B15360.155;45192 B15360.133;45270 B15360.156;41268 B15360.143;41737 B15360.115;45464 B15360.134;45570 B15360.157;45629 B15360.149;45691 B15360.158;45903 B15360.135;45987 B15360.118;45814 B15360.144;46046 B15360.159;46110 B15360.136;46169 B15360.120"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13227 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1089175) 67108864, degreeTerms% "13227 1;13232 -1;22451 -1;23885 -1;25537 -1;33036 -1;28869 -2;33773 -2;35402 -2;39722 -2;38688 -1;40527 -1;44120 -1;44537 -1;32484 -1;44871 -1;35542 -1;45017 -1;41080 -2;45272 -2;41739 -2;45572 -2;45696 -1;45988 -1;46051 -1;46170 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13232 B15360.88;22451 B15360.89;23885 B15360.90;25537 B15360.91;33036 B15360.92;28869 B15360.93;33773 B15360.94;35402 B15360.95;39722 B15360.96;28869 B15360.97;33773 B15360.98;35402 B15360.99;39722 B15360.100;38688 B15360.101;40527 B15360.102;44120 B15360.103;44537 B15360.104;32484 B15360.105;44871 B15360.163;35542 B15360.107;45017 B15360.108;41080 B15360.152;45272 B15360.153;41739 B15360.111;45572 B15360.154;41080 B15360.155;45272 B15360.156;41739 B15360.115;45572 B15360.157;45696 B15360.158;45988 B15360.118;46051 B15360.159;46170 B15360.120"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13227 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-734431) 67108864, degreeTerms% "13227 1;13231 -1;23314 -1;23885 -1;31719 -1;33036 -1;31823 -2;33773 -2;39056 -2;39722 -2;39988 -1;40527 -1;44420 -1;44537 -1;43911 -1;44871 -1;44930 -1;45017 -1;45190 -2;45272 -2;45466 -2;45572 -2;45904 -1;45988 -1;46111 -1;46170 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13231 B15360.88;23314 B15360.121;23885 B15360.90;31719 B15360.122;33036 B15360.92;31823 B15360.123;33773 B15360.94;39056 B15360.124;39722 B15360.96;31823 B15360.125;33773 B15360.98;39056 B15360.126;39722 B15360.100;39988 B15360.127;40527 B15360.102;44420 B15360.128;44537 B15360.104;43911 B15360.129;44871 B15360.163;44930 B15360.130;45017 B15360.108;45190 B15360.131;45272 B15360.153;45466 B15360.132;45572 B15360.154;45190 B15360.133;45272 B15360.156;45466 B15360.134;45572 B15360.157;45904 B15360.135;45988 B15360.118;46111 B15360.136;46170 B15360.120"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15488
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15504

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13227 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-692419) 67108864, degreeTerms% "13227 1;13230 -1;24372 -1;25537 -1;31719 -1;33036 -1;32791 -2;35402 -2;39056 -2;39722 -2;43989 -1;44120 -1;44420 -1;44537 -1;32967 -1;35542 -1;44930 -1;45017 -1;41274 -2;41739 -2;45466 -2;45572 -2;45822 -1;46051 -1;46111 -1;46170 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13230 B15360.88;24372 B15360.137;25537 B15360.91;31719 B15360.122;33036 B15360.92;32791 B15360.138;35402 B15360.95;39056 B15360.124;39722 B15360.96;32791 B15360.139;35402 B15360.99;39056 B15360.126;39722 B15360.100;43989 B15360.140;44120 B15360.103;44420 B15360.128;44537 B15360.104;32967 B15360.141;35542 B15360.107;44930 B15360.130;45017 B15360.108;41274 B15360.142;41739 B15360.111;45466 B15360.132;45572 B15360.154;41274 B15360.143;41739 B15360.115;45466 B15360.134;45572 B15360.157;45822 B15360.144;46051 B15360.159;46111 B15360.136;46170 B15360.120"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13227 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-156311) 8388608, degreeTerms% "13227 1;13229 -1;26797 -1;28869 -1;31823 -1;33773 -1;32791 -1;35402 -1;39056 -1;39722 -1;38206 -1;38688 -1;39988 -1;40527 -1;43989 -1;44120 -1;44420 -1;44537 -1;38982 -1;41080 -1;45190 -1;45272 -1;41274 -1;41739 -1;45466 -1;45572 -1;45634 -1;45696 -1;45904 -1;45988 -1;45822 -1;46051 -1;46111 -1;46170 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13229 B15360.145;26797 B15360.146;28869 B15360.93;31823 B15360.123;33773 B15360.94;32791 B15360.138;35402 B15360.95;39056 B15360.124;39722 B15360.96;38206 B15360.147;38688 B15360.101;39988 B15360.127;40527 B15360.102;43989 B15360.140;44120 B15360.103;44420 B15360.128;44537 B15360.104;38982 B15360.148;41080 B15360.152;45190 B15360.131;45272 B15360.153;41274 B15360.142;41739 B15360.111;45466 B15360.132;45572 B15360.154;45634 B15360.149;45696 B15360.158;45904 B15360.135;45988 B15360.118;45822 B15360.144;46051 B15360.159;46111 B15360.136;46170 B15360.120"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-156311) 8388608, degreeTerms% "13227 1;13229 -1;26797 -1;28869 -1;31823 -1;33773 -1;32791 -1;35402 -1;39056 -1;39722 -1;38206 -1;38688 -1;39988 -1;40527 -1;43989 -1;44120 -1;44420 -1;44537 -1;38982 -1;41080 -1;45190 -1;45272 -1;41274 -1;41739 -1;45466 -1;45572 -1;45634 -1;45696 -1;45904 -1;45988 -1;45822 -1;46051 -1;46111 -1;46170 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13227 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1244435) 67108864, degreeTerms% "13227 1;13228 -1;30920 -1;32484 -1;43911 -1;44871 -1;32967 -1;35542 -1;44930 -1;45017 -1;38982 -2;41080 -2;45190 -2;45272 -2;41274 -2;41739 -2;45466 -2;45572 -2;45634 -1;45696 -1;45904 -1;45988 -1;45822 -1;46051 -1;46111 -1;46170 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13228 B15360.88;30920 B15360.150;32484 B15360.105;43911 B15360.129;44871 B15360.163;32967 B15360.141;35542 B15360.107;44930 B15360.130;45017 B15360.108;38982 B15360.148;41080 B15360.152;45190 B15360.131;45272 B15360.153;41274 B15360.142;41739 B15360.111;45466 B15360.132;45572 B15360.154;38982 B15360.151;41080 B15360.155;45190 B15360.133;45272 B15360.156;41274 B15360.143;41739 B15360.115;45466 B15360.134;45572 B15360.157;45634 B15360.149;45696 B15360.158;45904 B15360.135;45988 B15360.118;45822 B15360.144;46051 B15360.159;46111 B15360.136;46170 B15360.120"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13233 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-708503) 33554432, degreeTerms% "13233 1;13239 -1;22452 -1;23886 -1;25547 -1;33037 -1;28841 -1;33753 -1;35404 -1;39723 -1;28874 -1;33776 -1;35428 -1;39746 -1;38671 -1;40512 -1;44121 -1;44538 -1;32485 -1;44874 -1;35550 -1;45020 -1;41070 -1;45262 -1;41742 -1;45576 -1;41100 -1;45276 -1;41788 -1;45589 -1;45706 -1;45989 -1;46062 -1;46171 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13239 B15360.88;22452 B15360.89;23886 B15360.90;25547 B15360.91;33037 B15360.92;28841 B15360.93;33753 B15360.94;35404 B15360.95;39723 B15360.96;28874 B15360.97;33776 B15360.98;35428 B15360.99;39746 B15360.100;38671 B15360.101;40512 B15360.102;44121 B15360.103;44538 B15360.104;32485 B15360.105;44874 B15360.163;35550 B15360.107;45020 B15360.108;41070 B15360.109;45262 B15360.160;41742 B15360.111;45576 B15360.154;41100 B15360.155;45276 B15360.114;41788 B15360.115;45589 B15360.116;45706 B15360.158;45989 B15360.118;46062 B15360.159;46171 B15360.120"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13233 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-842527) 33554432, degreeTerms% "13233 1;13238 -1;23315 -1;23886 -1;31720 -1;33037 -1;31811 -1;33753 -1;39057 -1;39723 -1;31826 -1;33776 -1;39068 -1;39746 -1;39977 -1;40512 -1;44421 -1;44538 -1;43912 -1;44874 -1;44933 -1;45020 -1;45171 -1;45262 -1;45470 -1;45576 -1;45217 -1;45276 -1;45506 -1;45589 -1;45905 -1;45989 -1;46112 -1;46171 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13238 B15360.88;23315 B15360.121;23886 B15360.90;31720 B15360.122;33037 B15360.92;31811 B15360.123;33753 B15360.94;39057 B15360.124;39723 B15360.96;31826 B15360.125;33776 B15360.98;39068 B15360.126;39746 B15360.100;39977 B15360.127;40512 B15360.102;44421 B15360.128;44538 B15360.104;43912 B15360.129;44874 B15360.163;44933 B15360.130;45020 B15360.108;45171 B15360.131;45262 B15360.160;45470 B15360.132;45576 B15360.154;45217 B15360.133;45276 B15360.114;45506 B15360.134;45589 B15360.116;45905 B15360.135;45989 B15360.118;46112 B15360.136;46171 B15360.120"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13233 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-650503) 33554432, degreeTerms% "13233 1;13237 -1;24401 -1;25547 -1;31720 -1;33037 -1;32824 -1;35404 -1;39057 -1;39723 -1;32849 -1;35428 -1;39068 -1;39746 -1;43991 -1;44121 -1;44421 -1;44538 -1;33009 -1;35550 -1;44933 -1;45020 -1;41319 -1;41742 -1;45470 -1;45576 -1;41340 -1;41788 -1;45506 -1;45589 -1;45860 -1;46062 -1;46112 -1;46171 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13237 B15360.88;24401 B15360.137;25547 B15360.91;31720 B15360.122;33037 B15360.92;32824 B15360.138;35404 B15360.95;39057 B15360.124;39723 B15360.96;32849 B15360.139;35428 B15360.99;39068 B15360.126;39746 B15360.100;43991 B15360.140;44121 B15360.103;44421 B15360.128;44538 B15360.104;33009 B15360.141;35550 B15360.107;44933 B15360.130;45020 B15360.108;41319 B15360.142;41742 B15360.111;45470 B15360.132;45576 B15360.154;41340 B15360.143;41788 B15360.115;45506 B15360.134;45589 B15360.116;45860 B15360.144;46062 B15360.159;46112 B15360.136;46171 B15360.120"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13233 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1243145) 67108864, degreeTerms% "13233 1;13236 -1;26773 -1;28841 -1;31811 -1;33753 -1;32824 -1;35404 -1;39057 -1;39723 -1;38191 -1;38671 -1;39977 -1;40512 -1;43991 -1;44121 -1;44421 -1;44538 -1;38954 -1;41070 -1;45171 -1;45262 -1;41319 -1;41742 -1;45470 -1;45576 -1;45644 -1;45706 -1;45905 -1;45989 -1;45860 -1;46062 -1;46112 -1;46171 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13236 B15360.88;26773 B15360.146;28841 B15360.93;31811 B15360.123;33753 B15360.94;32824 B15360.138;35404 B15360.95;39057 B15360.124;39723 B15360.96;38191 B15360.147;38671 B15360.101;39977 B15360.127;40512 B15360.102;43991 B15360.140;44121 B15360.103;44421 B15360.128;44538 B15360.104;38954 B15360.148;41070 B15360.109;45171 B15360.131;45262 B15360.160;41319 B15360.142;41742 B15360.111;45470 B15360.132;45576 B15360.154;45644 B15360.149;45706 B15360.158;45905 B15360.135;45989 B15360.118;45860 B15360.144;46062 B15360.159;46112 B15360.136;46171 B15360.120"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13233 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-701767) 33554432, degreeTerms% "13233 1;13235 -1;26824 -1;28874 -1;31826 -1;33776 -1;32849 -1;35428 -1;39068 -1;39746 -1;38191 -1;38671 -1;39977 -1;40512 -1;43991 -1;44121 -1;44421 -1;44538 -1;39026 -1;41100 -1;45217 -1;45276 -1;41340 -1;41788 -1;45506 -1;45589 -1;45644 -1;45706 -1;45905 -1;45989 -1;45860 -1;46062 -1;46112 -1;46171 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13235 B15360.88;26824 B15360.161;28874 B15360.97;31826 B15360.125;33776 B15360.98;32849 B15360.139;35428 B15360.99;39068 B15360.126;39746 B15360.100;38191 B15360.147;38671 B15360.101;39977 B15360.127;40512 B15360.102;43991 B15360.140;44121 B15360.103;44421 B15360.128;44538 B15360.104;39026 B15360.151;41100 B15360.155;45217 B15360.133;45276 B15360.114;41340 B15360.143;41788 B15360.115;45506 B15360.134;45589 B15360.116;45644 B15360.149;45706 B15360.158;45905 B15360.135;45989 B15360.118;45860 B15360.144;46062 B15360.159;46112 B15360.136;46171 B15360.120"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13233 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-632177) 33554432, degreeTerms% "13233 1;13234 -1;30921 -1;32485 -1;43912 -1;44874 -1;33009 -1;35550 -1;44933 -1;45020 -1;38954 -1;41070 -1;45171 -1;45262 -1;41319 -1;41742 -1;45470 -1;45576 -1;39026 -1;41100 -1;45217 -1;45276 -1;41340 -1;41788 -1;45506 -1;45589 -1;45644 -1;45706 -1;45905 -1;45989 -1;45860 -1;46062 -1;46112 -1;46171 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13234 B15360.88;30921 B15360.150;32485 B15360.105;43912 B15360.129;44874 B15360.163;33009 B15360.141;35550 B15360.107;44933 B15360.130;45020 B15360.108;38954 B15360.148;41070 B15360.109;45171 B15360.131;45262 B15360.160;41319 B15360.142;41742 B15360.111;45470 B15360.132;45576 B15360.154;39026 B15360.151;41100 B15360.155;45217 B15360.133;45276 B15360.114;41340 B15360.143;41788 B15360.115;45506 B15360.134;45589 B15360.116;45644 B15360.149;45706 B15360.158;45905 B15360.135;45989 B15360.118;45860 B15360.144;46062 B15360.159;46112 B15360.136;46171 B15360.120"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13240 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2114267) 67108864, degreeTerms% "13240 1;13245 -1;22453 -1;23887 -1;25548 -1;33038 -1;28844 -2;33755 -2;35407 -2;39725 -2;38672 -1;40513 -1;44122 -1;44539 -1;32486 -1;44876 -1;35551 -1;45023 -1;41075 -2;45267 -2;41746 -2;45579 -2;45707 -1;45990 -1;46063 -1;46172 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13245 B15360.88;22453 B15360.89;23887 B15360.90;25548 B15360.91;33038 B15360.92;28844 B15360.93;33755 B15360.94;35407 B15360.95;39725 B15360.96;28844 B15360.97;33755 B15360.98;35407 B15360.99;39725 B15360.100;38672 B15360.101;40513 B15360.102;44122 B15360.103;44539 B15360.104;32486 B15360.105;44876 B15360.163;35551 B15360.107;45023 B15360.108;41075 B15360.109;45267 B15360.160;41746 B15360.111;45579 B15360.154;41075 B15360.113;45267 B15360.165;41746 B15360.115;45579 B15360.157;45707 B15360.158;45990 B15360.118;46063 B15360.159;46172 B15360.120"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13240 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2131309) 67108864, degreeTerms% "13240 1;13244 -1;23316 -1;23887 -1;31721 -1;33038 -1;31813 -2;33755 -2;39058 -2;39725 -2;39978 -1;40513 -1;44422 -1;44539 -1;43913 -1;44876 -1;44936 -1;45023 -1;45175 -2;45267 -2;45473 -2;45579 -2;45906 -1;45990 -1;46113 -1;46172 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13244 B15360.88;23316 B15360.121;23887 B15360.90;31721 B15360.122;33038 B15360.92;31813 B15360.123;33755 B15360.94;39058 B15360.124;39725 B15360.96;31813 B15360.125;33755 B15360.98;39058 B15360.126;39725 B15360.100;39978 B15360.127;40513 B15360.102;44422 B15360.128;44539 B15360.104;43913 B15360.129;44876 B15360.163;44936 B15360.130;45023 B15360.108;45175 B15360.131;45267 B15360.160;45473 B15360.132;45579 B15360.154;45175 B15360.133;45267 B15360.165;45473 B15360.134;45579 B15360.157;45906 B15360.135;45990 B15360.118;46113 B15360.136;46172 B15360.120"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13240 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-452849) 16777216, degreeTerms% "13240 1;13243 -1;24402 -1;25548 -1;31721 -1;33038 -1;32829 -2;35407 -2;39058 -2;39725 -2;43992 -1;44122 -1;44422 -1;44539 -1;33010 -1;35551 -1;44936 -1;45023 -1;41322 -2;41746 -2;45473 -2;45579 -2;45861 -1;46063 -1;46113 -1;46172 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13243 B15360.88;24402 B15360.137;25548 B15360.91;31721 B15360.122;33038 B15360.92;32829 B15360.138;35407 B15360.95;39058 B15360.124;39725 B15360.96;32829 B15360.139;35407 B15360.99;39058 B15360.126;39725 B15360.100;43992 B15360.140;44122 B15360.103;44422 B15360.128;44539 B15360.104;33010 B15360.141;35551 B15360.107;44936 B15360.130;45023 B15360.108;41322 B15360.142;41746 B15360.111;45473 B15360.132;45579 B15360.154;41322 B15360.143;41746 B15360.115;45473 B15360.134;45579 B15360.157;45861 B15360.144;46063 B15360.159;46113 B15360.136;46172 B15360.120"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13240 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1540505) 67108864, degreeTerms% "13240 1;13242 -1;26779 -1;28844 -1;31813 -1;33755 -1;32829 -1;35407 -1;39058 -1;39725 -1;38192 -1;38672 -1;39978 -1;40513 -1;43992 -1;44122 -1;44422 -1;44539 -1;38963 -1;41075 -1;45175 -1;45267 -1;41322 -1;41746 -1;45473 -1;45579 -1;45645 -1;45707 -1;45906 -1;45990 -1;45861 -1;46063 -1;46113 -1;46172 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13242 B15360.145;26779 B15360.146;28844 B15360.93;31813 B15360.123;33755 B15360.94;32829 B15360.138;35407 B15360.95;39058 B15360.124;39725 B15360.96;38192 B15360.147;38672 B15360.101;39978 B15360.127;40513 B15360.102;43992 B15360.140;44122 B15360.103;44422 B15360.128;44539 B15360.104;38963 B15360.148;41075 B15360.109;45175 B15360.131;45267 B15360.160;41322 B15360.142;41746 B15360.111;45473 B15360.132;45579 B15360.154;45645 B15360.149;45707 B15360.158;45906 B15360.135;45990 B15360.118;45861 B15360.144;46063 B15360.159;46113 B15360.136;46172 B15360.120"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1540505) 67108864, degreeTerms% "13240 1;13242 -1;26779 -1;28844 -1;31813 -1;33755 -1;32829 -1;35407 -1;39058 -1;39725 -1;38192 -1;38672 -1;39978 -1;40513 -1;43992 -1;44122 -1;44422 -1;44539 -1;38963 -1;41075 -1;45175 -1;45267 -1;41322 -1;41746 -1;45473 -1;45579 -1;45645 -1;45707 -1;45906 -1;45990 -1;45861 -1;46063 -1;46113 -1;46172 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13240 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-218847) 8388608, degreeTerms% "13240 1;13241 -1;30922 -1;32486 -1;43913 -1;44876 -1;33010 -1;35551 -1;44936 -1;45023 -1;38963 -2;41075 -2;45175 -2;45267 -2;41322 -2;41746 -2;45473 -2;45579 -2;45645 -1;45707 -1;45906 -1;45990 -1;45861 -1;46063 -1;46113 -1;46172 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13241 B15360.88;30922 B15360.150;32486 B15360.105;43913 B15360.129;44876 B15360.163;33010 B15360.141;35551 B15360.107;44936 B15360.130;45023 B15360.108;38963 B15360.148;41075 B15360.109;45175 B15360.131;45267 B15360.160;41322 B15360.142;41746 B15360.111;45473 B15360.132;45579 B15360.154;38963 B15360.151;41075 B15360.113;45175 B15360.133;45267 B15360.165;41322 B15360.143;41746 B15360.115;45473 B15360.134;45579 B15360.157;45645 B15360.149;45707 B15360.158;45906 B15360.135;45990 B15360.118;45861 B15360.144;46063 B15360.159;46113 B15360.136;46172 B15360.120"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15504
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15520

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13246 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-343823) 67108864, degreeTerms% "13246 1;13252 -1;22454 -1;23888 -1;25549 -1;33040 -1;28845 -1;33757 -1;35406 -1;39726 -1;28875 -1;33778 -1;35422 -1;39747 -1;38675 -1;40515 -1;44123 -1;44540 -1;32468 -1;44875 -1;35544 -1;45022 -1;41072 -1;45266 -1;41743 -1;45578 -1;41085 -1;45277 -1;41758 -1;45590 -1;45698 -1;45991 -1;46053 -1;46173 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13252 B15360.88;22454 B15360.89;23888 B15360.90;25549 B15360.91;33040 B15360.92;28845 B15360.93;33757 B15360.94;35406 B15360.95;39726 B15360.96;28875 B15360.97;33778 B15360.98;35422 B15360.99;39747 B15360.100;38675 B15360.101;40515 B15360.102;44123 B15360.103;44540 B15360.104;32468 B15360.105;44875 B15360.106;35544 B15360.107;45022 B15360.108;41072 B15360.109;45266 B15360.160;41743 B15360.111;45578 B15360.154;41085 B15360.155;45277 B15360.165;41758 B15360.115;45590 B15360.157;45698 B15360.158;45991 B15360.118;46053 B15360.159;46173 B15360.120"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13246 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-418917) 33554432, degreeTerms% "13246 1;13251 -1;23317 -1;23888 -1;31722 -1;33040 -1;31814 -1;33757 -1;39059 -1;39726 -1;31827 -1;33778 -1;39069 -1;39747 -1;39980 -1;40515 -1;44423 -1;44540 -1;43900 -1;44875 -1;44935 -1;45022 -1;45174 -1;45266 -1;45472 -1;45578 -1;45208 -1;45277 -1;45496 -1;45590 -1;45907 -1;45991 -1;46114 -1;46173 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13251 B15360.88;23317 B15360.121;23888 B15360.90;31722 B15360.122;33040 B15360.92;31814 B15360.123;33757 B15360.94;39059 B15360.124;39726 B15360.96;31827 B15360.125;33778 B15360.98;39069 B15360.126;39747 B15360.100;39980 B15360.127;40515 B15360.102;44423 B15360.128;44540 B15360.104;43900 B15360.129;44875 B15360.106;44935 B15360.130;45022 B15360.108;45174 B15360.131;45266 B15360.160;45472 B15360.132;45578 B15360.154;45208 B15360.133;45277 B15360.165;45496 B15360.134;45590 B15360.157;45907 B15360.135;45991 B15360.118;46114 B15360.136;46173 B15360.120"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13246 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-314587) 67108864, degreeTerms% "13246 1;13250 -1;24403 -1;25549 -1;31722 -1;33040 -1;32828 -1;35406 -1;39059 -1;39726 -1;32847 -1;35422 -1;39069 -1;39747 -1;43993 -1;44123 -1;44423 -1;44540 -1;32997 -1;35544 -1;44935 -1;45022 -1;41320 -1;41743 -1;45472 -1;45578 -1;41329 -1;41758 -1;45496 -1;45590 -1;45854 -1;46053 -1;46114 -1;46173 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13250 B15360.88;24403 B15360.137;25549 B15360.91;31722 B15360.122;33040 B15360.92;32828 B15360.138;35406 B15360.95;39059 B15360.124;39726 B15360.96;32847 B15360.139;35422 B15360.99;39069 B15360.126;39747 B15360.100;43993 B15360.140;44123 B15360.103;44423 B15360.128;44540 B15360.104;32997 B15360.141;35544 B15360.107;44935 B15360.130;45022 B15360.108;41320 B15360.142;41743 B15360.111;45472 B15360.132;45578 B15360.154;41329 B15360.143;41758 B15360.115;45496 B15360.134;45590 B15360.157;45854 B15360.144;46053 B15360.159;46114 B15360.136;46173 B15360.120"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13246 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-292485) 33554432, degreeTerms% "13246 1;13249 -1;26780 -1;28845 -1;31814 -1;33757 -1;32828 -1;35406 -1;39059 -1;39726 -1;38194 -1;38675 -1;39980 -1;40515 -1;43993 -1;44123 -1;44423 -1;44540 -1;38958 -1;41072 -1;45174 -1;45266 -1;41320 -1;41743 -1;45472 -1;45578 -1;45636 -1;45698 -1;45907 -1;45991 -1;45854 -1;46053 -1;46114 -1;46173 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13249 B15360.88;26780 B15360.146;28845 B15360.93;31814 B15360.123;33757 B15360.94;32828 B15360.138;35406 B15360.95;39059 B15360.124;39726 B15360.96;38194 B15360.147;38675 B15360.101;39980 B15360.127;40515 B15360.102;43993 B15360.140;44123 B15360.103;44423 B15360.128;44540 B15360.104;38958 B15360.148;41072 B15360.109;45174 B15360.131;45266 B15360.160;41320 B15360.142;41743 B15360.111;45472 B15360.132;45578 B15360.154;45636 B15360.149;45698 B15360.158;45907 B15360.135;45991 B15360.118;45854 B15360.144;46053 B15360.159;46114 B15360.136;46173 B15360.120"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13246 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-235333) 16777216, degreeTerms% "13246 1;13248 -1;26825 -1;28875 -1;31827 -1;33778 -1;32847 -1;35422 -1;39069 -1;39747 -1;38194 -1;38675 -1;39980 -1;40515 -1;43993 -1;44123 -1;44423 -1;44540 -1;39001 -1;41085 -1;45208 -1;45277 -1;41329 -1;41758 -1;45496 -1;45590 -1;45636 -1;45698 -1;45907 -1;45991 -1;45854 -1;46053 -1;46114 -1;46173 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13248 B15360.88;26825 B15360.161;28875 B15360.97;31827 B15360.125;33778 B15360.98;32847 B15360.139;35422 B15360.99;39069 B15360.126;39747 B15360.100;38194 B15360.147;38675 B15360.101;39980 B15360.127;40515 B15360.102;43993 B15360.140;44123 B15360.103;44423 B15360.128;44540 B15360.104;39001 B15360.151;41085 B15360.155;45208 B15360.133;45277 B15360.165;41329 B15360.143;41758 B15360.115;45496 B15360.134;45590 B15360.157;45636 B15360.149;45698 B15360.158;45907 B15360.135;45991 B15360.118;45854 B15360.144;46053 B15360.159;46114 B15360.136;46173 B15360.120"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13246 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-291573) 16777216, degreeTerms% "13246 1;13247 -1;30895 -1;32468 -1;43900 -1;44875 -1;32997 -1;35544 -1;44935 -1;45022 -1;38958 -1;41072 -1;45174 -1;45266 -1;41320 -1;41743 -1;45472 -1;45578 -1;39001 -1;41085 -1;45208 -1;45277 -1;41329 -1;41758 -1;45496 -1;45590 -1;45636 -1;45698 -1;45907 -1;45991 -1;45854 -1;46053 -1;46114 -1;46173 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13247 B15360.88;30895 B15360.150;32468 B15360.105;43900 B15360.129;44875 B15360.106;32997 B15360.141;35544 B15360.107;44935 B15360.130;45022 B15360.108;38958 B15360.148;41072 B15360.109;45174 B15360.131;45266 B15360.160;41320 B15360.142;41743 B15360.111;45472 B15360.132;45578 B15360.154;39001 B15360.151;41085 B15360.155;45208 B15360.133;45277 B15360.165;41329 B15360.143;41758 B15360.115;45496 B15360.134;45590 B15360.157;45636 B15360.149;45698 B15360.158;45907 B15360.135;45991 B15360.118;45854 B15360.144;46053 B15360.159;46114 B15360.136;46173 B15360.120"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13253 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1835213) 67108864, degreeTerms% "13253 1;13259 -1;22456 -1;23889 -1;25551 -1;33041 -1;28850 -1;33758 -1;35409 -1;39727 -1;28880 -1;33779 -1;35431 -1;39748 -1;38676 -1;40516 -1;44124 -1;44541 -1;32493 -1;44878 -1;35555 -1;45025 -1;41079 -1;45271 -1;41749 -1;45582 -1;41102 -1;45279 -1;41791 -1;45595 -1;45710 -1;45996 -1;46067 -1;46177 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13259 B15360.88;22456 B15360.89;23889 B15360.90;25551 B15360.91;33041 B15360.92;28850 B15360.93;33758 B15360.94;35409 B15360.95;39727 B15360.96;28880 B15360.97;33779 B15360.98;35431 B15360.99;39748 B15360.100;38676 B15360.101;40516 B15360.102;44124 B15360.103;44541 B15360.104;32493 B15360.105;44878 B15360.163;35555 B15360.107;45025 B15360.108;41079 B15360.109;45271 B15360.160;41749 B15360.111;45582 B15360.154;41102 B15360.155;45279 B15360.114;41791 B15360.115;45595 B15360.116;45710 B15360.158;45996 B15360.118;46067 B15360.159;46177 B15360.120"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13253 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-178159) 8388608, degreeTerms% "13253 1;13258 -1;23293 -1;23889 -1;31705 -1;33041 -1;31784 -1;33758 -1;39060 -1;39727 -1;31786 -1;33779 -1;39070 -1;39748 -1;39956 -1;40516 -1;44424 -1;44541 -1;43887 -1;44878 -1;44938 -1;45025 -1;45179 -1;45271 -1;45476 -1;45582 -1;45221 -1;45279 -1;45509 -1;45595 -1;45912 -1;45996 -1;46118 -1;46177 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13258 B15360.88;23293 B15360.121;23889 B15360.90;31705 B15360.164;33041 B15360.92;31784 B15360.123;33758 B15360.94;39060 B15360.124;39727 B15360.96;31786 B15360.125;33779 B15360.98;39070 B15360.126;39748 B15360.100;39956 B15360.127;40516 B15360.102;44424 B15360.128;44541 B15360.104;43887 B15360.129;44878 B15360.163;44938 B15360.130;45025 B15360.108;45179 B15360.131;45271 B15360.160;45476 B15360.132;45582 B15360.154;45221 B15360.133;45279 B15360.114;45509 B15360.134;45595 B15360.116;45912 B15360.135;45996 B15360.118;46118 B15360.136;46177 B15360.120"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13253 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-310021) 33554432, degreeTerms% "13253 1;13257 -1;24377 -1;25551 -1;31705 -1;33041 -1;32800 -1;35409 -1;39060 -1;39727 -1;32805 -1;35431 -1;39070 -1;39748 -1;43994 -1;44124 -1;44424 -1;44541 -1;32984 -1;35555 -1;44938 -1;45025 -1;41302 -1;41749 -1;45476 -1;45582 -1;41305 -1;41791 -1;45509 -1;45595 -1;45847 -1;46067 -1;46118 -1;46177 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13257 B15360.88;24377 B15360.137;25551 B15360.91;31705 B15360.164;33041 B15360.92;32800 B15360.138;35409 B15360.95;39060 B15360.124;39727 B15360.96;32805 B15360.139;35431 B15360.99;39070 B15360.126;39748 B15360.100;43994 B15360.140;44124 B15360.103;44424 B15360.128;44541 B15360.104;32984 B15360.141;35555 B15360.107;44938 B15360.130;45025 B15360.108;41302 B15360.142;41749 B15360.111;45476 B15360.132;45582 B15360.154;41305 B15360.143;41791 B15360.115;45509 B15360.134;45595 B15360.116;45847 B15360.144;46067 B15360.159;46118 B15360.136;46177 B15360.120"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13253 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-481753) 33554432, degreeTerms% "13253 1;13256 -1;26781 -1;28850 -1;31784 -1;33758 -1;32800 -1;35409 -1;39060 -1;39727 -1;38195 -1;38676 -1;39956 -1;40516 -1;43994 -1;44124 -1;44424 -1;44541 -1;38964 -1;41079 -1;45179 -1;45271 -1;41302 -1;41749 -1;45476 -1;45582 -1;45649 -1;45710 -1;45912 -1;45996 -1;45847 -1;46067 -1;46118 -1;46177 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13256 B15360.88;26781 B15360.146;28850 B15360.93;31784 B15360.123;33758 B15360.94;32800 B15360.138;35409 B15360.95;39060 B15360.124;39727 B15360.96;38195 B15360.147;38676 B15360.101;39956 B15360.127;40516 B15360.102;43994 B15360.140;44124 B15360.103;44424 B15360.128;44541 B15360.104;38964 B15360.148;41079 B15360.109;45179 B15360.131;45271 B15360.160;41302 B15360.142;41749 B15360.111;45476 B15360.132;45582 B15360.154;45649 B15360.149;45710 B15360.158;45912 B15360.135;45996 B15360.118;45847 B15360.144;46067 B15360.159;46118 B15360.136;46177 B15360.120"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13253 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-303461) 33554432, degreeTerms% "13253 1;13255 -1;26826 -1;28880 -1;31786 -1;33779 -1;32805 -1;35431 -1;39070 -1;39748 -1;38195 -1;38676 -1;39956 -1;40516 -1;43994 -1;44124 -1;44424 -1;44541 -1;39027 -1;41102 -1;45221 -1;45279 -1;41305 -1;41791 -1;45509 -1;45595 -1;45649 -1;45710 -1;45912 -1;45996 -1;45847 -1;46067 -1;46118 -1;46177 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13255 B15360.88;26826 B15360.161;28880 B15360.97;31786 B15360.125;33779 B15360.98;32805 B15360.139;35431 B15360.99;39070 B15360.126;39748 B15360.100;38195 B15360.147;38676 B15360.101;39956 B15360.127;40516 B15360.102;43994 B15360.140;44124 B15360.103;44424 B15360.128;44541 B15360.104;39027 B15360.151;41102 B15360.155;45221 B15360.133;45279 B15360.114;41305 B15360.143;41791 B15360.115;45509 B15360.134;45595 B15360.116;45649 B15360.149;45710 B15360.158;45912 B15360.135;45996 B15360.118;45847 B15360.144;46067 B15360.159;46118 B15360.136;46177 B15360.120"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13253 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-422531) 67108864, degreeTerms% "13253 1;13254 -1;30926 -1;32493 -1;43887 -1;44878 -1;32984 -1;35555 -1;44938 -1;45025 -1;38964 -1;41079 -1;45179 -1;45271 -1;41302 -1;41749 -1;45476 -1;45582 -1;39027 -1;41102 -1;45221 -1;45279 -1;41305 -1;41791 -1;45509 -1;45595 -1;45649 -1;45710 -1;45912 -1;45996 -1;45847 -1;46067 -1;46118 -1;46177 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13254 B15360.88;30926 B15360.150;32493 B15360.105;43887 B15360.129;44878 B15360.163;32984 B15360.141;35555 B15360.107;44938 B15360.130;45025 B15360.108;38964 B15360.148;41079 B15360.109;45179 B15360.131;45271 B15360.160;41302 B15360.142;41749 B15360.111;45476 B15360.132;45582 B15360.154;39027 B15360.151;41102 B15360.155;45221 B15360.133;45279 B15360.114;41305 B15360.143;41791 B15360.115;45509 B15360.134;45595 B15360.116;45649 B15360.149;45710 B15360.158;45912 B15360.135;45996 B15360.118;45847 B15360.144;46067 B15360.159;46118 B15360.136;46177 B15360.120"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13260 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-571297) 33554432, degreeTerms% "13260 1;13266 -1;22457 -1;23890 -1;25555 -1;33043 -1;28851 -1;33760 -1;35412 -1;39729 -1;28881 -1;33781 -1;35436 -1;39750 -1;38677 -1;40517 -1;44125 -1;44542 -1;32489 -1;44881 -1;35556 -1;45029 -1;41081 -1;45274 -1;41754 -1;45588 -1;41104 -1;45280 -1;41796 -1;45596 -1;45711 -1;45997 -1;46068 -1;46178 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13266 B15360.88;22457 B15360.89;23890 B15360.90;25555 B15360.91;33043 B15360.92;28851 B15360.93;33760 B15360.94;35412 B15360.95;39729 B15360.96;28881 B15360.97;33781 B15360.98;35436 B15360.99;39750 B15360.100;38677 B15360.101;40517 B15360.102;44125 B15360.103;44542 B15360.104;32489 B15360.105;44881 B15360.163;35556 B15360.107;45029 B15360.108;41081 B15360.109;45274 B15360.160;41754 B15360.111;45588 B15360.154;41104 B15360.113;45280 B15360.114;41796 B15360.115;45596 B15360.116;45711 B15360.158;45997 B15360.118;46068 B15360.159;46178 B15360.120"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13260 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-920567) 67108864, degreeTerms% "13260 1;13265 -1;23300 -1;23890 -1;31713 -1;33043 -1;31803 -1;33760 -1;39062 -1;39729 -1;31805 -1;33781 -1;39072 -1;39750 -1;39971 -1;40517 -1;44426 -1;44542 -1;43870 -1;44881 -1;44943 -1;45029 -1;45182 -1;45274 -1;45482 -1;45588 -1;45224 -1;45280 -1;45515 -1;45596 -1;45913 -1;45997 -1;46119 -1;46178 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13265 B15360.88;23300 B15360.121;23890 B15360.90;31713 B15360.164;33043 B15360.92;31803 B15360.123;33760 B15360.94;39062 B15360.124;39729 B15360.96;31805 B15360.125;33781 B15360.98;39072 B15360.126;39750 B15360.100;39971 B15360.127;40517 B15360.102;44426 B15360.128;44542 B15360.104;43870 B15360.129;44881 B15360.163;44943 B15360.130;45029 B15360.108;45182 B15360.131;45274 B15360.160;45482 B15360.132;45588 B15360.154;45224 B15360.133;45280 B15360.114;45515 B15360.134;45596 B15360.116;45913 B15360.135;45997 B15360.118;46119 B15360.136;46178 B15360.120"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13260 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1108995) 67108864, degreeTerms% "13260 1;13264 -1;24404 -1;25555 -1;31713 -1;33043 -1;32830 -1;35412 -1;39062 -1;39729 -1;32850 -1;35436 -1;39072 -1;39750 -1;43995 -1;44125 -1;44426 -1;44542 -1;33002 -1;35556 -1;44943 -1;45029 -1;41326 -1;41754 -1;45482 -1;45588 -1;41344 -1;41796 -1;45515 -1;45596 -1;45864 -1;46068 -1;46119 -1;46178 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13264 B15360.88;24404 B15360.137;25555 B15360.91;31713 B15360.164;33043 B15360.92;32830 B15360.138;35412 B15360.95;39062 B15360.124;39729 B15360.96;32850 B15360.139;35436 B15360.99;39072 B15360.126;39750 B15360.100;43995 B15360.140;44125 B15360.103;44426 B15360.128;44542 B15360.104;33002 B15360.141;35556 B15360.107;44943 B15360.130;45029 B15360.108;41326 B15360.142;41754 B15360.111;45482 B15360.132;45588 B15360.154;41344 B15360.143;41796 B15360.115;45515 B15360.134;45596 B15360.116;45864 B15360.144;46068 B15360.159;46119 B15360.136;46178 B15360.120"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13260 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-575361) 67108864, degreeTerms% "13260 1;13263 -1;26782 -1;28851 -1;31803 -1;33760 -1;32830 -1;35412 -1;39062 -1;39729 -1;38196 -1;38677 -1;39971 -1;40517 -1;43995 -1;44125 -1;44426 -1;44542 -1;38959 -1;41081 -1;45182 -1;45274 -1;41326 -1;41754 -1;45482 -1;45588 -1;45651 -1;45711 -1;45913 -1;45997 -1;45864 -1;46068 -1;46119 -1;46178 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13263 B15360.88;26782 B15360.146;28851 B15360.93;31803 B15360.123;33760 B15360.94;32830 B15360.138;35412 B15360.95;39062 B15360.124;39729 B15360.96;38196 B15360.147;38677 B15360.101;39971 B15360.127;40517 B15360.102;43995 B15360.140;44125 B15360.103;44426 B15360.128;44542 B15360.104;38959 B15360.148;41081 B15360.109;45182 B15360.131;45274 B15360.160;41326 B15360.142;41754 B15360.111;45482 B15360.132;45588 B15360.154;45651 B15360.149;45711 B15360.158;45913 B15360.135;45997 B15360.118;45864 B15360.144;46068 B15360.159;46119 B15360.136;46178 B15360.120"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15520
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15536

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13260 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-518261) 67108864, degreeTerms% "13260 1;13262 -1;26827 -1;28881 -1;31805 -1;33781 -1;32850 -1;35436 -1;39072 -1;39750 -1;38196 -1;38677 -1;39971 -1;40517 -1;43995 -1;44125 -1;44426 -1;44542 -1;39008 -1;41104 -1;45224 -1;45280 -1;41344 -1;41796 -1;45515 -1;45596 -1;45651 -1;45711 -1;45913 -1;45997 -1;45864 -1;46068 -1;46119 -1;46178 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13262 B15360.88;26827 B15360.161;28881 B15360.97;31805 B15360.125;33781 B15360.98;32850 B15360.139;35436 B15360.99;39072 B15360.126;39750 B15360.100;38196 B15360.147;38677 B15360.101;39971 B15360.127;40517 B15360.102;43995 B15360.140;44125 B15360.103;44426 B15360.128;44542 B15360.104;39008 B15360.151;41104 B15360.113;45224 B15360.133;45280 B15360.114;41344 B15360.143;41796 B15360.115;45515 B15360.134;45596 B15360.116;45651 B15360.149;45711 B15360.158;45913 B15360.135;45997 B15360.118;45864 B15360.144;46068 B15360.159;46119 B15360.136;46178 B15360.120"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13260 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-415725) 16777216, degreeTerms% "13260 1;13261 -1;30903 -1;32489 -1;43870 -1;44881 -1;33002 -1;35556 -1;44943 -1;45029 -1;38959 -1;41081 -1;45182 -1;45274 -1;41326 -1;41754 -1;45482 -1;45588 -1;39008 -1;41104 -1;45224 -1;45280 -1;41344 -1;41796 -1;45515 -1;45596 -1;45651 -1;45711 -1;45913 -1;45997 -1;45864 -1;46068 -1;46119 -1;46178 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13261 B15360.88;30903 B15360.150;32489 B15360.105;43870 B15360.129;44881 B15360.163;33002 B15360.141;35556 B15360.107;44943 B15360.130;45029 B15360.108;38959 B15360.148;41081 B15360.109;45182 B15360.131;45274 B15360.160;41326 B15360.142;41754 B15360.111;45482 B15360.132;45588 B15360.154;39008 B15360.151;41104 B15360.113;45224 B15360.133;45280 B15360.114;41344 B15360.143;41796 B15360.115;45515 B15360.134;45596 B15360.116;45651 B15360.149;45711 B15360.158;45913 B15360.135;45997 B15360.118;45864 B15360.144;46068 B15360.159;46119 B15360.136;46178 B15360.120"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13267 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-167209) 8388608, degreeTerms% "13267 1;13273 -1;22458 -1;23891 -1;25552 -1;33044 -1;28847 -1;33761 -1;35408 -1;39730 -1;28882 -1;33785 -1;35432 -1;39753 -1;38679 -1;40519 -1;44126 -1;44544 -1;32491 -1;44877 -1;35553 -1;45024 -1;41076 -1;45268 -1;41747 -1;45580 -1;41103 -1;45282 -1;41792 -1;45598 -1;45708 -1;45998 -1;46065 -1;46179 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13273 B15360.88;22458 B15360.89;23891 B15360.90;25552 B15360.91;33044 B15360.92;28847 B15360.93;33761 B15360.94;35408 B15360.95;39730 B15360.96;28882 B15360.97;33785 B15360.98;35432 B15360.99;39753 B15360.100;38679 B15360.101;40519 B15360.102;44126 B15360.103;44544 B15360.104;32491 B15360.105;44877 B15360.163;35553 B15360.107;45024 B15360.108;41076 B15360.109;45268 B15360.160;41747 B15360.111;45580 B15360.154;41103 B15360.155;45282 B15360.166;41792 B15360.115;45598 B15360.116;45708 B15360.158;45998 B15360.118;46065 B15360.159;46179 B15360.120"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13267 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1458117) 33554432, degreeTerms% "13267 1;13272 -1;23318 -1;23891 -1;31723 -1;33044 -1;31815 -1;33761 -1;39063 -1;39730 -1;31831 -1;33785 -1;39075 -1;39753 -1;39982 -1;40519 -1;44428 -1;44544 -1;43914 -1;44877 -1;44937 -1;45024 -1;45176 -1;45268 -1;45474 -1;45580 -1;45222 -1;45282 -1;45510 -1;45598 -1;45914 -1;45998 -1;46120 -1;46179 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13272 B15360.88;23318 B15360.121;23891 B15360.90;31723 B15360.122;33044 B15360.92;31815 B15360.123;33761 B15360.94;39063 B15360.124;39730 B15360.96;31831 B15360.125;33785 B15360.98;39075 B15360.126;39753 B15360.100;39982 B15360.127;40519 B15360.102;44428 B15360.128;44544 B15360.104;43914 B15360.129;44877 B15360.163;44937 B15360.130;45024 B15360.108;45176 B15360.131;45268 B15360.160;45474 B15360.132;45580 B15360.154;45222 B15360.133;45282 B15360.166;45510 B15360.134;45598 B15360.116;45914 B15360.135;45998 B15360.118;46120 B15360.136;46179 B15360.120"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13267 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-166623) 8388608, degreeTerms% "13267 1;13271 -1;24385 -1;25552 -1;31723 -1;33044 -1;32779 -1;35408 -1;39063 -1;39730 -1;32814 -1;35432 -1;39075 -1;39753 -1;43996 -1;44126 -1;44428 -1;44544 -1;32975 -1;35553 -1;44937 -1;45024 -1;41281 -1;41747 -1;45474 -1;45580 -1;41314 -1;41792 -1;45510 -1;45598 -1;45837 -1;46065 -1;46120 -1;46179 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13271 B15360.88;24385 B15360.137;25552 B15360.91;31723 B15360.122;33044 B15360.92;32779 B15360.138;35408 B15360.95;39063 B15360.124;39730 B15360.96;32814 B15360.139;35432 B15360.99;39075 B15360.126;39753 B15360.100;43996 B15360.140;44126 B15360.103;44428 B15360.128;44544 B15360.104;32975 B15360.141;35553 B15360.107;44937 B15360.130;45024 B15360.108;41281 B15360.142;41747 B15360.111;45474 B15360.132;45580 B15360.154;41314 B15360.143;41792 B15360.115;45510 B15360.134;45598 B15360.116;45837 B15360.144;46065 B15360.159;46120 B15360.136;46179 B15360.120"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13267 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1699221) 67108864, degreeTerms% "13267 1;13270 -1;26774 -1;28847 -1;31815 -1;33761 -1;32779 -1;35408 -1;39063 -1;39730 -1;38198 -1;38679 -1;39982 -1;40519 -1;43996 -1;44126 -1;44428 -1;44544 -1;38955 -1;41076 -1;45176 -1;45268 -1;41281 -1;41747 -1;45474 -1;45580 -1;45647 -1;45708 -1;45914 -1;45998 -1;45837 -1;46065 -1;46120 -1;46179 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13270 B15360.88;26774 B15360.146;28847 B15360.93;31815 B15360.123;33761 B15360.94;32779 B15360.138;35408 B15360.95;39063 B15360.124;39730 B15360.96;38198 B15360.147;38679 B15360.101;39982 B15360.127;40519 B15360.102;43996 B15360.140;44126 B15360.103;44428 B15360.128;44544 B15360.104;38955 B15360.148;41076 B15360.109;45176 B15360.131;45268 B15360.160;41281 B15360.142;41747 B15360.111;45474 B15360.132;45580 B15360.154;45647 B15360.149;45708 B15360.158;45914 B15360.135;45998 B15360.118;45837 B15360.144;46065 B15360.159;46120 B15360.136;46179 B15360.120"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13267 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1826451) 67108864, degreeTerms% "13267 1;13269 -1;26828 -1;28882 -1;31831 -1;33785 -1;32814 -1;35432 -1;39075 -1;39753 -1;38198 -1;38679 -1;39982 -1;40519 -1;43996 -1;44126 -1;44428 -1;44544 -1;39028 -1;41103 -1;45222 -1;45282 -1;41314 -1;41792 -1;45510 -1;45598 -1;45647 -1;45708 -1;45914 -1;45998 -1;45837 -1;46065 -1;46120 -1;46179 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13269 B15360.88;26828 B15360.161;28882 B15360.97;31831 B15360.125;33785 B15360.98;32814 B15360.139;35432 B15360.99;39075 B15360.126;39753 B15360.100;38198 B15360.147;38679 B15360.101;39982 B15360.127;40519 B15360.102;43996 B15360.140;44126 B15360.103;44428 B15360.128;44544 B15360.104;39028 B15360.151;41103 B15360.155;45222 B15360.133;45282 B15360.166;41314 B15360.143;41792 B15360.115;45510 B15360.134;45598 B15360.116;45647 B15360.149;45708 B15360.158;45914 B15360.135;45998 B15360.118;45837 B15360.144;46065 B15360.159;46120 B15360.136;46179 B15360.120"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13267 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1925057) 67108864, degreeTerms% "13267 1;13268 -1;30924 -1;32491 -1;43914 -1;44877 -1;32975 -1;35553 -1;44937 -1;45024 -1;38955 -1;41076 -1;45176 -1;45268 -1;41281 -1;41747 -1;45474 -1;45580 -1;39028 -1;41103 -1;45222 -1;45282 -1;41314 -1;41792 -1;45510 -1;45598 -1;45647 -1;45708 -1;45914 -1;45998 -1;45837 -1;46065 -1;46120 -1;46179 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13268 B15360.88;30924 B15360.150;32491 B15360.105;43914 B15360.129;44877 B15360.163;32975 B15360.141;35553 B15360.107;44937 B15360.130;45024 B15360.108;38955 B15360.148;41076 B15360.109;45176 B15360.131;45268 B15360.160;41281 B15360.142;41747 B15360.111;45474 B15360.132;45580 B15360.154;39028 B15360.151;41103 B15360.155;45222 B15360.133;45282 B15360.166;41314 B15360.143;41792 B15360.115;45510 B15360.134;45598 B15360.116;45647 B15360.149;45708 B15360.158;45914 B15360.135;45998 B15360.118;45837 B15360.144;46065 B15360.159;46120 B15360.136;46179 B15360.120"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13274 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-58415) 4194304, degreeTerms% "13274 1;13280 -1;22459 -1;23892 -1;25553 -1;33045 -1;28852 -1;33764 -1;35410 -1;39732 -1;28877 -1;33782 -1;35430 -1;39751 -1;38681 -1;40520 -1;44127 -1;44545 -1;32492 -1;44879 -1;35554 -1;45026 -1;41080 -1;45272 -1;41750 -1;45583 -1;41101 -1;45281 -1;41789 -1;45597 -1;45709 -1;45999 -1;46066 -1;46180 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13280 B15360.88;22459 B15360.89;23892 B15360.90;25553 B15360.91;33045 B15360.92;28852 B15360.93;33764 B15360.94;35410 B15360.95;39732 B15360.96;28877 B15360.97;33782 B15360.98;35430 B15360.99;39751 B15360.100;38681 B15360.101;40520 B15360.102;44127 B15360.103;44545 B15360.104;32492 B15360.105;44879 B15360.163;35554 B15360.107;45026 B15360.108;41080 B15360.109;45272 B15360.160;41750 B15360.111;45583 B15360.154;41101 B15360.155;45281 B15360.114;41789 B15360.115;45597 B15360.116;45709 B15360.158;45999 B15360.118;46066 B15360.159;46180 B15360.120"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13274 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-203323) 8388608, degreeTerms% "13274 1;13279 -1;23319 -1;23892 -1;31724 -1;33045 -1;31818 -1;33764 -1;39065 -1;39732 -1;31828 -1;33782 -1;39073 -1;39751 -1;39984 -1;40520 -1;44429 -1;44545 -1;43915 -1;44879 -1;44940 -1;45026 -1;45180 -1;45272 -1;45477 -1;45583 -1;45218 -1;45281 -1;45507 -1;45597 -1;45915 -1;45999 -1;46121 -1;46180 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13279 B15360.88;23319 B15360.121;23892 B15360.90;31724 B15360.122;33045 B15360.92;31818 B15360.123;33764 B15360.94;39065 B15360.124;39732 B15360.96;31828 B15360.125;33782 B15360.98;39073 B15360.126;39751 B15360.100;39984 B15360.127;40520 B15360.102;44429 B15360.128;44545 B15360.104;43915 B15360.129;44879 B15360.163;44940 B15360.130;45026 B15360.108;45180 B15360.131;45272 B15360.160;45477 B15360.132;45583 B15360.154;45218 B15360.133;45281 B15360.114;45507 B15360.134;45597 B15360.116;45915 B15360.135;45999 B15360.118;46121 B15360.136;46180 B15360.120"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13274 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-964407) 67108864, degreeTerms% "13274 1;13278 -1;24386 -1;25553 -1;31724 -1;33045 -1;32809 -1;35410 -1;39065 -1;39732 -1;32784 -1;35430 -1;39073 -1;39751 -1;43997 -1;44127 -1;44429 -1;44545 -1;32976 -1;35554 -1;44940 -1;45026 -1;41311 -1;41750 -1;45477 -1;45583 -1;41284 -1;41789 -1;45507 -1;45597 -1;45838 -1;46066 -1;46121 -1;46180 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13278 B15360.88;24386 B15360.167;25553 B15360.91;31724 B15360.122;33045 B15360.92;32809 B15360.138;35410 B15360.95;39065 B15360.124;39732 B15360.96;32784 B15360.139;35430 B15360.99;39073 B15360.126;39751 B15360.100;43997 B15360.140;44127 B15360.103;44429 B15360.128;44545 B15360.104;32976 B15360.168;35554 B15360.107;44940 B15360.130;45026 B15360.108;41311 B15360.142;41750 B15360.111;45477 B15360.132;45583 B15360.154;41284 B15360.143;41789 B15360.115;45507 B15360.134;45597 B15360.116;45838 B15360.169;46066 B15360.159;46121 B15360.136;46180 B15360.120"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13274 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-298057) 16777216, degreeTerms% "13274 1;13277 -1;26783 -1;28852 -1;31818 -1;33764 -1;32809 -1;35410 -1;39065 -1;39732 -1;38200 -1;38681 -1;39984 -1;40520 -1;43997 -1;44127 -1;44429 -1;44545 -1;38965 -1;41080 -1;45180 -1;45272 -1;41311 -1;41750 -1;45477 -1;45583 -1;45648 -1;45709 -1;45915 -1;45999 -1;45838 -1;46066 -1;46121 -1;46180 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13277 B15360.88;26783 B15360.146;28852 B15360.93;31818 B15360.123;33764 B15360.94;32809 B15360.138;35410 B15360.95;39065 B15360.124;39732 B15360.96;38200 B15360.147;38681 B15360.101;39984 B15360.127;40520 B15360.102;43997 B15360.140;44127 B15360.103;44429 B15360.128;44545 B15360.104;38965 B15360.148;41080 B15360.109;45180 B15360.131;45272 B15360.160;41311 B15360.142;41750 B15360.111;45477 B15360.132;45583 B15360.154;45648 B15360.149;45709 B15360.158;45915 B15360.135;45999 B15360.118;45838 B15360.169;46066 B15360.159;46121 B15360.136;46180 B15360.120"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13274 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-674967) 67108864, degreeTerms% "13274 1;13276 -1;26789 -1;28877 -1;31828 -1;33782 -1;32784 -1;35430 -1;39073 -1;39751 -1;38200 -1;38681 -1;39984 -1;40520 -1;43997 -1;44127 -1;44429 -1;44545 -1;38974 -1;41101 -1;45218 -1;45281 -1;41284 -1;41789 -1;45507 -1;45597 -1;45648 -1;45709 -1;45915 -1;45999 -1;45838 -1;46066 -1;46121 -1;46180 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13276 B15360.88;26789 B15360.161;28877 B15360.97;31828 B15360.125;33782 B15360.98;32784 B15360.139;35430 B15360.99;39073 B15360.126;39751 B15360.100;38200 B15360.147;38681 B15360.101;39984 B15360.127;40520 B15360.102;43997 B15360.140;44127 B15360.103;44429 B15360.128;44545 B15360.104;38974 B15360.151;41101 B15360.155;45218 B15360.133;45281 B15360.114;41284 B15360.143;41789 B15360.115;45507 B15360.134;45597 B15360.116;45648 B15360.149;45709 B15360.158;45915 B15360.135;45999 B15360.118;45838 B15360.169;46066 B15360.159;46121 B15360.136;46180 B15360.120"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13274 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1103885) 33554432, degreeTerms% "13274 1;13275 -1;30925 -1;32492 -1;43915 -1;44879 -1;32976 -1;35554 -1;44940 -1;45026 -1;38965 -1;41080 -1;45180 -1;45272 -1;41311 -1;41750 -1;45477 -1;45583 -1;38974 -1;41101 -1;45218 -1;45281 -1;41284 -1;41789 -1;45507 -1;45597 -1;45648 -1;45709 -1;45915 -1;45999 -1;45838 -1;46066 -1;46121 -1;46180 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13275 B15360.88;30925 B15360.150;32492 B15360.105;43915 B15360.129;44879 B15360.163;32976 B15360.168;35554 B15360.107;44940 B15360.130;45026 B15360.108;38965 B15360.148;41080 B15360.109;45180 B15360.131;45272 B15360.160;41311 B15360.142;41750 B15360.111;45477 B15360.132;45583 B15360.154;38974 B15360.151;41101 B15360.155;45218 B15360.133;45281 B15360.114;41284 B15360.143;41789 B15360.115;45507 B15360.134;45597 B15360.116;45648 B15360.149;45709 B15360.158;45915 B15360.135;45999 B15360.118;45838 B15360.169;46066 B15360.159;46121 B15360.136;46180 B15360.120"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13281 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-47621) 2097152, degreeTerms% "13281 1;13287 -1;22460 -1;23893 -1;25556 -1;33047 -1;28848 -1;33762 -1;35411 -1;39734 -1;28878 -1;33783 -1;35434 -1;39755 -1;38678 -1;40518 -1;44128 -1;44546 -1;32494 -1;44880 -1;35557 -1;45027 -1;41078 -1;45270 -1;41752 -1;45585 -1;41103 -1;45282 -1;41794 -1;45599 -1;45712 -1;46000 -1;46069 -1;46181 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13287 B15360.88;22460 B15360.89;23893 B15360.90;25556 B15360.91;33047 B15360.92;28848 B15360.93;33762 B15360.94;35411 B15360.95;39734 B15360.96;28878 B15360.97;33783 B15360.98;35434 B15360.99;39755 B15360.100;38678 B15360.101;40518 B15360.102;44128 B15360.103;44546 B15360.104;32494 B15360.105;44880 B15360.163;35557 B15360.107;45027 B15360.108;41078 B15360.109;45270 B15360.160;41752 B15360.111;45585 B15360.154;41103 B15360.113;45282 B15360.114;41794 B15360.115;45599 B15360.116;45712 B15360.158;46000 B15360.118;46069 B15360.159;46181 B15360.120"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 3), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13281 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-204869) 8388608, degreeTerms% "13281 1;13286 -1;23320 -1;23893 -1;31726 -1;33047 -1;31816 -1;33762 -1;39067 -1;39734 -1;31829 -1;33783 -1;39077 -1;39755 -1;39981 -1;40518 -1;44432 -1;44546 -1;43916 -1;44880 -1;44941 -1;45027 -1;45178 -1;45270 -1;45479 -1;45585 -1;45220 -1;45282 -1;45512 -1;45599 -1;45916 -1;46000 -1;46122 -1;46181 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13286 B15360.88;23320 B15360.121;23893 B15360.90;31726 B15360.122;33047 B15360.92;31816 B15360.123;33762 B15360.94;39067 B15360.124;39734 B15360.96;31829 B15360.125;33783 B15360.98;39077 B15360.126;39755 B15360.100;39981 B15360.127;40518 B15360.102;44432 B15360.128;44546 B15360.104;43916 B15360.129;44880 B15360.163;44941 B15360.130;45027 B15360.108;45178 B15360.131;45270 B15360.160;45479 B15360.132;45585 B15360.154;45220 B15360.133;45282 B15360.114;45512 B15360.134;45599 B15360.116;45916 B15360.135;46000 B15360.118;46122 B15360.136;46181 B15360.120"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15536
end
