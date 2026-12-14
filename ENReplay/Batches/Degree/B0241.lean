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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951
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
namespace EN.Certificate.ReplayDegreeRows.Rows15424

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13145 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (216193) 67108864, degreeTerms% "13145 1;13150 -1;22436 -1;23872 -1;25529 -1;33017 -1;28854 -2;33742 -2;35396 -2;39697 -2;38663 -1;40506 -1;44107 -1;44519 -1;32478 -1;44867 -1;35538 -1;45013 -1;41074 -2;45265 -2;41732 -2;45564 -2;45690 -1;45969 -1;46044 -1;46150 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13150 B15360.88;22436 B15360.89;23872 B15360.90;25529 B15360.91;33017 B15360.92;28854 B15360.93;33742 B15360.94;35396 B15360.95;39697 B15360.96;28854 B15360.97;33742 B15360.98;35396 B15360.99;39697 B15360.100;38663 B15360.101;40506 B15360.102;44107 B15360.103;44519 B15360.104;32478 B15360.105;44867 B15360.106;35538 B15360.107;45013 B15360.108;41074 B15360.152;45265 B15360.153;41732 B15360.111;45564 B15360.154;41074 B15360.155;45265 B15360.156;41732 B15360.115;45564 B15360.157;45690 B15360.158;45969 B15360.118;46044 B15360.159;46150 B15360.120"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13145 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-201689) 33554432, degreeTerms% "13145 1;13149 -1;23284 -1;23872 -1;31702 -1;33017 -1;31774 -2;33742 -2;39033 -2;39697 -2;39948 -1;40506 -1;44401 -1;44519 -1;43878 -1;44867 -1;44928 -1;45013 -1;45185 -2;45265 -2;45458 -2;45564 -2;45885 -1;45969 -1;46091 -1;46150 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13149 B15360.88;23284 B15360.121;23872 B15360.90;31702 B15360.122;33017 B15360.92;31774 B15360.123;33742 B15360.94;39033 B15360.124;39697 B15360.96;31774 B15360.125;33742 B15360.98;39033 B15360.126;39697 B15360.100;39948 B15360.127;40506 B15360.102;44401 B15360.128;44519 B15360.104;43878 B15360.129;44867 B15360.106;44928 B15360.130;45013 B15360.108;45185 B15360.131;45265 B15360.153;45458 B15360.132;45564 B15360.154;45185 B15360.133;45265 B15360.156;45458 B15360.134;45564 B15360.157;45885 B15360.135;45969 B15360.118;46091 B15360.136;46150 B15360.120"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13145 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-23427) 8388608, degreeTerms% "13145 1;13148 -1;24368 -1;25529 -1;31702 -1;33017 -1;32793 -2;35396 -2;39033 -2;39697 -2;43973 -1;44107 -1;44401 -1;44519 -1;32966 -1;35538 -1;44928 -1;45013 -1;41271 -2;41732 -2;45458 -2;45564 -2;45818 -1;46044 -1;46091 -1;46150 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13148 B15360.88;24368 B15360.137;25529 B15360.91;31702 B15360.122;33017 B15360.92;32793 B15360.138;35396 B15360.95;39033 B15360.124;39697 B15360.96;32793 B15360.139;35396 B15360.99;39033 B15360.126;39697 B15360.100;43973 B15360.140;44107 B15360.103;44401 B15360.128;44519 B15360.104;32966 B15360.141;35538 B15360.107;44928 B15360.130;45013 B15360.108;41271 B15360.142;41732 B15360.111;45458 B15360.132;45564 B15360.154;41271 B15360.143;41732 B15360.115;45458 B15360.134;45564 B15360.157;45818 B15360.144;46044 B15360.159;46091 B15360.136;46150 B15360.120"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13145 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-416657) 67108864, degreeTerms% "13145 1;13147 -1;26812 -1;28854 -1;31774 -1;33742 -1;32793 -1;35396 -1;39033 -1;39697 -1;38184 -1;38663 -1;39948 -1;40506 -1;43973 -1;44107 -1;44401 -1;44519 -1;39018 -1;41074 -1;45185 -1;45265 -1;41271 -1;41732 -1;45458 -1;45564 -1;45628 -1;45690 -1;45885 -1;45969 -1;45818 -1;46044 -1;46091 -1;46150 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13147 B15360.145;26812 B15360.146;28854 B15360.93;31774 B15360.123;33742 B15360.94;32793 B15360.138;35396 B15360.95;39033 B15360.124;39697 B15360.96;38184 B15360.147;38663 B15360.101;39948 B15360.127;40506 B15360.102;43973 B15360.140;44107 B15360.103;44401 B15360.128;44519 B15360.104;39018 B15360.148;41074 B15360.152;45185 B15360.131;45265 B15360.153;41271 B15360.142;41732 B15360.111;45458 B15360.132;45564 B15360.154;45628 B15360.149;45690 B15360.158;45885 B15360.135;45969 B15360.118;45818 B15360.144;46044 B15360.159;46091 B15360.136;46150 B15360.120"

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

noncomputable def row4 : WeightedRow := ⟨mkRat (-416657) 67108864, degreeTerms% "13145 1;13147 -1;26812 -1;28854 -1;31774 -1;33742 -1;32793 -1;35396 -1;39033 -1;39697 -1;38184 -1;38663 -1;39948 -1;40506 -1;43973 -1;44107 -1;44401 -1;44519 -1;39018 -1;41074 -1;45185 -1;45265 -1;41271 -1;41732 -1;45458 -1;45564 -1;45628 -1;45690 -1;45885 -1;45969 -1;45818 -1;46044 -1;46091 -1;46150 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13145 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-682807) 33554432, degreeTerms% "13145 1;13146 -1;30917 -1;32478 -1;43878 -1;44867 -1;32966 -1;35538 -1;44928 -1;45013 -1;39018 -2;41074 -2;45185 -2;45265 -2;41271 -2;41732 -2;45458 -2;45564 -2;45628 -1;45690 -1;45885 -1;45969 -1;45818 -1;46044 -1;46091 -1;46150 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13146 B15360.88;30917 B15360.150;32478 B15360.105;43878 B15360.129;44867 B15360.106;32966 B15360.141;35538 B15360.107;44928 B15360.130;45013 B15360.108;39018 B15360.148;41074 B15360.152;45185 B15360.131;45265 B15360.153;41271 B15360.142;41732 B15360.111;45458 B15360.132;45564 B15360.154;39018 B15360.151;41074 B15360.155;45185 B15360.133;45265 B15360.156;41271 B15360.143;41732 B15360.115;45458 B15360.134;45564 B15360.157;45628 B15360.149;45690 B15360.158;45885 B15360.135;45969 B15360.118;45818 B15360.144;46044 B15360.159;46091 B15360.136;46150 B15360.120"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13151 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1064383) 67108864, degreeTerms% "13151 1;13157 -1;22437 -1;23873 -1;25539 -1;33018 -1;28842 -1;33741 -1;35405 -1;39698 -1;28855 -1;33743 -1;35415 -1;39700 -1;38662 -1;40505 -1;44108 -1;44520 -1;32487 -1;44868 -1;35552 -1;45021 -1;41073 -1;45264 -1;41745 -1;45577 -1;41092 -1;45266 -1;41779 -1;45578 -1;45698 -1;45970 -1;46053 -1;46151 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13157 B15360.88;22437 B15360.89;23873 B15360.90;25539 B15360.91;33018 B15360.92;28842 B15360.93;33741 B15360.94;35405 B15360.95;39698 B15360.96;28855 B15360.97;33743 B15360.98;35415 B15360.99;39700 B15360.100;38662 B15360.101;40505 B15360.102;44108 B15360.103;44520 B15360.104;32487 B15360.105;44868 B15360.106;35552 B15360.107;45021 B15360.108;41073 B15360.109;45264 B15360.160;41745 B15360.111;45577 B15360.154;41092 B15360.113;45266 B15360.114;41779 B15360.115;45578 B15360.116;45698 B15360.117;45970 B15360.118;46053 B15360.119;46151 B15360.120"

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
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13151 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1236449) 67108864, degreeTerms% "13151 1;13156 -1;23285 -1;23873 -1;31703 -1;33018 -1;31773 -1;33741 -1;39034 -1;39698 -1;31775 -1;33743 -1;39035 -1;39700 -1;39947 -1;40505 -1;44402 -1;44520 -1;43879 -1;44868 -1;44934 -1;45021 -1;45173 -1;45264 -1;45471 -1;45577 -1;45198 -1;45266 -1;45485 -1;45578 -1;45886 -1;45970 -1;46092 -1;46151 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13156 B15360.88;23285 B15360.121;23873 B15360.90;31703 B15360.122;33018 B15360.92;31773 B15360.123;33741 B15360.94;39034 B15360.124;39698 B15360.96;31775 B15360.125;33743 B15360.98;39035 B15360.126;39700 B15360.100;39947 B15360.127;40505 B15360.102;44402 B15360.128;44520 B15360.104;43879 B15360.129;44868 B15360.106;44934 B15360.130;45021 B15360.108;45173 B15360.131;45264 B15360.160;45471 B15360.132;45577 B15360.154;45198 B15360.133;45266 B15360.114;45485 B15360.134;45578 B15360.116;45886 B15360.135;45970 B15360.118;46092 B15360.136;46151 B15360.120"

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
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13151 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1055195) 67108864, degreeTerms% "13151 1;13155 -1;24397 -1;25539 -1;31703 -1;33018 -1;32827 -1;35405 -1;39034 -1;39698 -1;32844 -1;35415 -1;39035 -1;39700 -1;43974 -1;44108 -1;44402 -1;44520 -1;33011 -1;35552 -1;44934 -1;45021 -1;41321 -1;41745 -1;45471 -1;45577 -1;41335 -1;41779 -1;45485 -1;45578 -1;45862 -1;46053 -1;46092 -1;46151 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13155 B15360.88;24397 B15360.137;25539 B15360.91;31703 B15360.122;33018 B15360.92;32827 B15360.138;35405 B15360.95;39034 B15360.124;39698 B15360.96;32844 B15360.139;35415 B15360.99;39035 B15360.126;39700 B15360.100;43974 B15360.140;44108 B15360.103;44402 B15360.128;44520 B15360.104;33011 B15360.141;35552 B15360.107;44934 B15360.130;45021 B15360.108;41321 B15360.142;41745 B15360.111;45471 B15360.132;45577 B15360.154;41335 B15360.143;41779 B15360.115;45485 B15360.134;45578 B15360.116;45862 B15360.144;46053 B15360.119;46092 B15360.136;46151 B15360.120"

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
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13151 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-617465) 33554432, degreeTerms% "13151 1;13154 -1;26777 -1;28842 -1;31773 -1;33741 -1;32827 -1;35405 -1;39034 -1;39698 -1;38183 -1;38662 -1;39947 -1;40505 -1;43974 -1;44108 -1;44402 -1;44520 -1;38962 -1;41073 -1;45173 -1;45264 -1;41321 -1;41745 -1;45471 -1;45577 -1;45646 -1;45698 -1;45886 -1;45970 -1;45862 -1;46053 -1;46092 -1;46151 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13154 B15360.88;26777 B15360.146;28842 B15360.93;31773 B15360.123;33741 B15360.94;32827 B15360.138;35405 B15360.95;39034 B15360.124;39698 B15360.96;38183 B15360.147;38662 B15360.101;39947 B15360.127;40505 B15360.102;43974 B15360.140;44108 B15360.103;44402 B15360.128;44520 B15360.104;38962 B15360.148;41073 B15360.109;45173 B15360.131;45264 B15360.160;41321 B15360.142;41745 B15360.111;45471 B15360.132;45577 B15360.154;45646 B15360.149;45698 B15360.117;45886 B15360.135;45970 B15360.118;45862 B15360.144;46053 B15360.119;46092 B15360.136;46151 B15360.120"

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
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13151 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1235865) 67108864, degreeTerms% "13151 1;13153 -1;26813 -1;28855 -1;31775 -1;33743 -1;32844 -1;35415 -1;39035 -1;39700 -1;38183 -1;38662 -1;39947 -1;40505 -1;43974 -1;44108 -1;44402 -1;44520 -1;39023 -1;41092 -1;45198 -1;45266 -1;41335 -1;41779 -1;45485 -1;45578 -1;45646 -1;45698 -1;45886 -1;45970 -1;45862 -1;46053 -1;46092 -1;46151 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13153 B15360.88;26813 B15360.161;28855 B15360.97;31775 B15360.125;33743 B15360.98;32844 B15360.139;35415 B15360.99;39035 B15360.126;39700 B15360.100;38183 B15360.147;38662 B15360.101;39947 B15360.127;40505 B15360.102;43974 B15360.140;44108 B15360.103;44402 B15360.128;44520 B15360.104;39023 B15360.151;41092 B15360.113;45198 B15360.133;45266 B15360.114;41335 B15360.143;41779 B15360.115;45485 B15360.134;45578 B15360.116;45646 B15360.149;45698 B15360.117;45886 B15360.135;45970 B15360.118;45862 B15360.144;46053 B15360.119;46092 B15360.136;46151 B15360.120"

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
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13151 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1089181) 67108864, degreeTerms% "13151 1;13152 -1;30923 -1;32487 -1;43879 -1;44868 -1;33011 -1;35552 -1;44934 -1;45021 -1;38962 -1;41073 -1;45173 -1;45264 -1;41321 -1;41745 -1;45471 -1;45577 -1;39023 -1;41092 -1;45198 -1;45266 -1;41335 -1;41779 -1;45485 -1;45578 -1;45646 -1;45698 -1;45886 -1;45970 -1;45862 -1;46053 -1;46092 -1;46151 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13152 B15360.88;30923 B15360.150;32487 B15360.105;43879 B15360.129;44868 B15360.106;33011 B15360.141;35552 B15360.107;44934 B15360.130;45021 B15360.108;38962 B15360.148;41073 B15360.109;45173 B15360.131;45264 B15360.160;41321 B15360.142;41745 B15360.111;45471 B15360.132;45577 B15360.154;39023 B15360.151;41092 B15360.113;45198 B15360.133;45266 B15360.114;41335 B15360.143;41779 B15360.115;45485 B15360.134;45578 B15360.116;45646 B15360.149;45698 B15360.117;45886 B15360.135;45970 B15360.118;45862 B15360.144;46053 B15360.119;46092 B15360.136;46151 B15360.120"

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
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13158 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1510983) 67108864, degreeTerms% "13158 1;13163 -1;22438 -1;23874 -1;25540 -1;33020 -1;28856 -2;33745 -2;35414 -2;39701 -2;38665 -1;40507 -1;44109 -1;44521 -1;32469 -1;44866 -1;35545 -1;45032 -1;41084 -2;45267 -2;41757 -2;45579 -2;45699 -1;45971 -1;46054 -1;46152 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13163 B15360.88;22438 B15360.89;23874 B15360.90;25540 B15360.91;33020 B15360.92;28856 B15360.93;33745 B15360.94;35414 B15360.95;39701 B15360.96;28856 B15360.97;33745 B15360.98;35414 B15360.99;39701 B15360.100;38665 B15360.101;40507 B15360.102;44109 B15360.103;44521 B15360.104;32469 B15360.105;44866 B15360.106;35545 B15360.107;45032 B15360.108;41084 B15360.109;45267 B15360.110;41757 B15360.111;45579 B15360.112;41084 B15360.113;45267 B15360.114;41757 B15360.115;45579 B15360.116;45699 B15360.158;45971 B15360.118;46054 B15360.159;46152 B15360.120"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13158 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1529333) 67108864, degreeTerms% "13158 1;13162 -1;23286 -1;23874 -1;31704 -1;33020 -1;31776 -2;33745 -2;39036 -2;39701 -2;39949 -1;40507 -1;44403 -1;44521 -1;43876 -1;44866 -1;44946 -1;45032 -1;45197 -2;45267 -2;45484 -2;45579 -2;45887 -1;45971 -1;46093 -1;46152 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13162 B15360.88;23286 B15360.121;23874 B15360.90;31704 B15360.122;33020 B15360.92;31776 B15360.123;33745 B15360.94;39036 B15360.124;39701 B15360.96;31776 B15360.125;33745 B15360.98;39036 B15360.126;39701 B15360.100;39949 B15360.127;40507 B15360.102;44403 B15360.128;44521 B15360.104;43876 B15360.129;44866 B15360.106;44946 B15360.130;45032 B15360.108;45197 B15360.131;45267 B15360.110;45484 B15360.132;45579 B15360.112;45197 B15360.133;45267 B15360.114;45484 B15360.134;45579 B15360.116;45887 B15360.135;45971 B15360.118;46093 B15360.136;46152 B15360.120"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13158 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1125757) 67108864, degreeTerms% "13158 1;13161 -1;24398 -1;25540 -1;31704 -1;33020 -1;32843 -2;35414 -2;39036 -2;39701 -2;43975 -1;44109 -1;44403 -1;44521 -1;32998 -1;35545 -1;44946 -1;45032 -1;41328 -2;41757 -2;45484 -2;45579 -2;45855 -1;46054 -1;46093 -1;46152 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13161 B15360.88;24398 B15360.137;25540 B15360.91;31704 B15360.122;33020 B15360.92;32843 B15360.138;35414 B15360.95;39036 B15360.124;39701 B15360.96;32843 B15360.139;35414 B15360.99;39036 B15360.126;39701 B15360.100;43975 B15360.140;44109 B15360.103;44403 B15360.128;44521 B15360.104;32998 B15360.141;35545 B15360.107;44946 B15360.130;45032 B15360.108;41328 B15360.142;41757 B15360.111;45484 B15360.132;45579 B15360.112;41328 B15360.143;41757 B15360.115;45484 B15360.134;45579 B15360.116;45855 B15360.144;46054 B15360.159;46093 B15360.136;46152 B15360.120"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13158 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-408571) 33554432, degreeTerms% "13158 1;13160 -1;26814 -1;28856 -1;31776 -1;33745 -1;32843 -1;35414 -1;39036 -1;39701 -1;38185 -1;38665 -1;39949 -1;40507 -1;43975 -1;44109 -1;44403 -1;44521 -1;39000 -1;41084 -1;45197 -1;45267 -1;41328 -1;41757 -1;45484 -1;45579 -1;45637 -1;45699 -1;45887 -1;45971 -1;45855 -1;46054 -1;46093 -1;46152 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13160 B15360.145;26814 B15360.146;28856 B15360.93;31776 B15360.123;33745 B15360.94;32843 B15360.138;35414 B15360.95;39036 B15360.124;39701 B15360.96;38185 B15360.147;38665 B15360.101;39949 B15360.127;40507 B15360.102;43975 B15360.140;44109 B15360.103;44403 B15360.128;44521 B15360.104;39000 B15360.148;41084 B15360.109;45197 B15360.131;45267 B15360.110;41328 B15360.142;41757 B15360.111;45484 B15360.132;45579 B15360.112;45637 B15360.149;45699 B15360.158;45887 B15360.135;45971 B15360.118;45855 B15360.144;46054 B15360.159;46093 B15360.136;46152 B15360.120"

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

end EN.Certificate.ReplayDegreeRows.Rows15424
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15440

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13158 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-408571) 33554432, degreeTerms% "13158 1;13160 -1;26814 -1;28856 -1;31776 -1;33745 -1;32843 -1;35414 -1;39036 -1;39701 -1;38185 -1;38665 -1;39949 -1;40507 -1;43975 -1;44109 -1;44403 -1;44521 -1;39000 -1;41084 -1;45197 -1;45267 -1;41328 -1;41757 -1;45484 -1;45579 -1;45637 -1;45699 -1;45887 -1;45971 -1;45855 -1;46054 -1;46093 -1;46152 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13160 B15360.145;26814 B15360.146;28856 B15360.93;31776 B15360.123;33745 B15360.94;32843 B15360.138;35414 B15360.95;39036 B15360.124;39701 B15360.96;38185 B15360.147;38665 B15360.101;39949 B15360.127;40507 B15360.102;43975 B15360.140;44109 B15360.103;44403 B15360.128;44521 B15360.104;39000 B15360.148;41084 B15360.109;45197 B15360.131;45267 B15360.110;41328 B15360.142;41757 B15360.111;45484 B15360.132;45579 B15360.112;45637 B15360.149;45699 B15360.158;45887 B15360.135;45971 B15360.118;45855 B15360.144;46054 B15360.159;46093 B15360.136;46152 B15360.120"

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
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13158 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-990721) 67108864, degreeTerms% "13158 1;13159 -1;30896 -1;32469 -1;43876 -1;44866 -1;32998 -1;35545 -1;44946 -1;45032 -1;39000 -2;41084 -2;45197 -2;45267 -2;41328 -2;41757 -2;45484 -2;45579 -2;45637 -1;45699 -1;45887 -1;45971 -1;45855 -1;46054 -1;46093 -1;46152 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13159 B15360.88;30896 B15360.150;32469 B15360.105;43876 B15360.129;44866 B15360.106;32998 B15360.141;35545 B15360.107;44946 B15360.130;45032 B15360.108;39000 B15360.148;41084 B15360.109;45197 B15360.131;45267 B15360.110;41328 B15360.142;41757 B15360.111;45484 B15360.132;45579 B15360.112;39000 B15360.151;41084 B15360.113;45197 B15360.133;45267 B15360.114;41328 B15360.143;41757 B15360.115;45484 B15360.134;45579 B15360.116;45637 B15360.149;45699 B15360.158;45887 B15360.135;45971 B15360.118;45855 B15360.144;46054 B15360.159;46093 B15360.136;46152 B15360.120"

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
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13164 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-551547) 33554432, degreeTerms% "13164 1;13169 -1;22440 -1;23875 -1;25542 -1;33021 -1;28861 -2;33746 -2;35417 -2;39702 -2;38666 -1;40508 -1;44110 -1;44522 -1;32500 -1;44870 -1;35561 -1;45034 -1;41096 -2;45269 -2;41782 -2;45584 -2;45702 -1;45975 -1;46058 -1;46157 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13169 B15360.88;22440 B15360.89;23875 B15360.90;25542 B15360.91;33021 B15360.92;28861 B15360.93;33746 B15360.94;35417 B15360.95;39702 B15360.96;28861 B15360.97;33746 B15360.98;35417 B15360.99;39702 B15360.100;38666 B15360.101;40508 B15360.102;44110 B15360.103;44522 B15360.104;32500 B15360.105;44870 B15360.106;35561 B15360.107;45034 B15360.108;41096 B15360.109;45269 B15360.110;41782 B15360.111;45584 B15360.112;41096 B15360.113;45269 B15360.114;41782 B15360.115;45584 B15360.116;45702 B15360.117;45975 B15360.118;46058 B15360.119;46157 B15360.120"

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
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13164 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-197583) 8388608, degreeTerms% "13164 1;13168 -1;23281 -1;23875 -1;31699 -1;33021 -1;31770 -2;33746 -2;39037 -2;39702 -2;39944 -1;40508 -1;44404 -1;44522 -1;43874 -1;44870 -1;44947 -1;45034 -1;45202 -2;45269 -2;45488 -2;45584 -2;45891 -1;45975 -1;46098 -1;46157 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13168 B15360.88;23281 B15360.121;23875 B15360.90;31699 B15360.122;33021 B15360.92;31770 B15360.123;33746 B15360.94;39037 B15360.124;39702 B15360.96;31770 B15360.125;33746 B15360.98;39037 B15360.126;39702 B15360.100;39944 B15360.127;40508 B15360.102;44404 B15360.128;44522 B15360.104;43874 B15360.129;44870 B15360.106;44947 B15360.130;45034 B15360.108;45202 B15360.131;45269 B15360.110;45488 B15360.132;45584 B15360.112;45202 B15360.133;45269 B15360.114;45488 B15360.134;45584 B15360.116;45891 B15360.135;45975 B15360.118;46098 B15360.136;46157 B15360.120"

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
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13164 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1288513) 67108864, degreeTerms% "13164 1;13167 -1;24376 -1;25542 -1;31699 -1;33021 -1;32803 -2;35417 -2;39037 -2;39702 -2;43976 -1;44110 -1;44404 -1;44522 -1;32985 -1;35561 -1;44947 -1;45034 -1;41304 -2;41782 -2;45488 -2;45584 -2;45848 -1;46058 -1;46098 -1;46157 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13167 B15360.88;24376 B15360.137;25542 B15360.91;31699 B15360.122;33021 B15360.92;32803 B15360.138;35417 B15360.95;39037 B15360.124;39702 B15360.96;32803 B15360.139;35417 B15360.99;39037 B15360.126;39702 B15360.100;43976 B15360.140;44110 B15360.103;44404 B15360.128;44522 B15360.104;32985 B15360.141;35561 B15360.107;44947 B15360.130;45034 B15360.108;41304 B15360.142;41782 B15360.111;45488 B15360.132;45584 B15360.112;41304 B15360.143;41782 B15360.115;45488 B15360.134;45584 B15360.116;45848 B15360.144;46058 B15360.119;46098 B15360.136;46157 B15360.120"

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
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13164 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-321795) 16777216, degreeTerms% "13164 1;13166 -1;26815 -1;28861 -1;31770 -1;33746 -1;32803 -1;35417 -1;39037 -1;39702 -1;38186 -1;38666 -1;39944 -1;40508 -1;43976 -1;44110 -1;44404 -1;44522 -1;39024 -1;41096 -1;45202 -1;45269 -1;41304 -1;41782 -1;45488 -1;45584 -1;45657 -1;45702 -1;45891 -1;45975 -1;45848 -1;46058 -1;46098 -1;46157 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13166 B15360.145;26815 B15360.146;28861 B15360.93;31770 B15360.123;33746 B15360.94;32803 B15360.138;35417 B15360.95;39037 B15360.124;39702 B15360.96;38186 B15360.147;38666 B15360.101;39944 B15360.127;40508 B15360.102;43976 B15360.140;44110 B15360.103;44404 B15360.128;44522 B15360.104;39024 B15360.148;41096 B15360.109;45202 B15360.131;45269 B15360.110;41304 B15360.142;41782 B15360.111;45488 B15360.132;45584 B15360.112;45657 B15360.149;45702 B15360.117;45891 B15360.135;45975 B15360.118;45848 B15360.144;46058 B15360.119;46098 B15360.136;46157 B15360.120"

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

noncomputable def row6 : WeightedRow := ⟨mkRat (-321795) 16777216, degreeTerms% "13164 1;13166 -1;26815 -1;28861 -1;31770 -1;33746 -1;32803 -1;35417 -1;39037 -1;39702 -1;38186 -1;38666 -1;39944 -1;40508 -1;43976 -1;44110 -1;44404 -1;44522 -1;39024 -1;41096 -1;45202 -1;45269 -1;41304 -1;41782 -1;45488 -1;45584 -1;45657 -1;45702 -1;45891 -1;45975 -1;45848 -1;46058 -1;46098 -1;46157 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13164 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-524197) 33554432, degreeTerms% "13164 1;13165 -1;30930 -1;32500 -1;43874 -1;44870 -1;32985 -1;35561 -1;44947 -1;45034 -1;39024 -2;41096 -2;45202 -2;45269 -2;41304 -2;41782 -2;45488 -2;45584 -2;45657 -1;45702 -1;45891 -1;45975 -1;45848 -1;46058 -1;46098 -1;46157 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13165 B15360.88;30930 B15360.150;32500 B15360.105;43874 B15360.129;44870 B15360.106;32985 B15360.141;35561 B15360.107;44947 B15360.130;45034 B15360.108;39024 B15360.148;41096 B15360.109;45202 B15360.131;45269 B15360.110;41304 B15360.142;41782 B15360.111;45488 B15360.132;45584 B15360.112;39024 B15360.151;41096 B15360.113;45202 B15360.133;45269 B15360.114;41304 B15360.143;41782 B15360.115;45488 B15360.134;45584 B15360.116;45657 B15360.149;45702 B15360.117;45891 B15360.135;45975 B15360.118;45848 B15360.144;46058 B15360.119;46098 B15360.136;46157 B15360.120"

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
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13170 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-15673) 2097152, degreeTerms% "13170 1;13175 -1;22441 -1;23876 -1;25545 -1;33023 -1;28862 -2;33748 -2;35420 -2;39704 -2;38667 -1;40509 -1;44111 -1;44523 -1;32497 -1;44869 -1;35563 -1;45038 -1;41098 -2;45270 -2;41787 -2;45585 -2;45703 -1;45976 -1;46059 -1;46158 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13175 B15360.88;22441 B15360.89;23876 B15360.90;25545 B15360.91;33023 B15360.92;28862 B15360.93;33748 B15360.94;35420 B15360.95;39704 B15360.96;28862 B15360.97;33748 B15360.98;35420 B15360.99;39704 B15360.100;38667 B15360.101;40509 B15360.102;44111 B15360.103;44523 B15360.104;32497 B15360.105;44869 B15360.106;35563 B15360.107;45038 B15360.108;41098 B15360.109;45270 B15360.110;41787 B15360.111;45585 B15360.112;41098 B15360.113;45270 B15360.114;41787 B15360.115;45585 B15360.116;45703 B15360.117;45976 B15360.118;46059 B15360.119;46158 B15360.120"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13170 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-548605) 67108864, degreeTerms% "13170 1;13174 -1;23282 -1;23876 -1;31701 -1;33023 -1;31772 -2;33748 -2;39039 -2;39704 -2;39946 -1;40509 -1;44406 -1;44523 -1;43864 -1;44869 -1;44951 -1;45038 -1;45205 -2;45270 -2;45494 -2;45585 -2;45892 -1;45976 -1;46099 -1;46158 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13174 B15360.88;23282 B15360.121;23876 B15360.90;31701 B15360.122;33023 B15360.92;31772 B15360.123;33748 B15360.94;39039 B15360.124;39704 B15360.96;31772 B15360.125;33748 B15360.98;39039 B15360.126;39704 B15360.100;39946 B15360.127;40509 B15360.102;44406 B15360.128;44523 B15360.104;43864 B15360.129;44869 B15360.106;44951 B15360.130;45038 B15360.108;45205 B15360.131;45270 B15360.110;45494 B15360.132;45585 B15360.112;45205 B15360.133;45270 B15360.114;45494 B15360.134;45585 B15360.116;45892 B15360.135;45976 B15360.118;46099 B15360.136;46158 B15360.120"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13170 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-216705) 33554432, degreeTerms% "13170 1;13173 -1;24399 -1;25545 -1;31701 -1;33023 -1;32845 -2;35420 -2;39039 -2;39704 -2;43977 -1;44111 -1;44406 -1;44523 -1;33003 -1;35563 -1;44951 -1;45038 -1;41339 -2;41787 -2;45494 -2;45585 -2;45870 -1;46059 -1;46099 -1;46158 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13173 B15360.88;24399 B15360.137;25545 B15360.91;31701 B15360.122;33023 B15360.92;32845 B15360.138;35420 B15360.95;39039 B15360.124;39704 B15360.96;32845 B15360.139;35420 B15360.99;39039 B15360.126;39704 B15360.100;43977 B15360.140;44111 B15360.103;44406 B15360.128;44523 B15360.104;33003 B15360.141;35563 B15360.107;44951 B15360.130;45038 B15360.108;41339 B15360.142;41787 B15360.111;45494 B15360.132;45585 B15360.112;41339 B15360.143;41787 B15360.115;45494 B15360.134;45585 B15360.116;45870 B15360.144;46059 B15360.119;46099 B15360.136;46158 B15360.120"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13170 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-196799) 33554432, degreeTerms% "13170 1;13172 -1;26816 -1;28862 -1;31772 -1;33748 -1;32845 -1;35420 -1;39039 -1;39704 -1;38187 -1;38667 -1;39946 -1;40509 -1;43977 -1;44111 -1;44406 -1;44523 -1;39007 -1;41098 -1;45205 -1;45270 -1;41339 -1;41787 -1;45494 -1;45585 -1;45659 -1;45703 -1;45892 -1;45976 -1;45870 -1;46059 -1;46099 -1;46158 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13172 B15360.145;26816 B15360.146;28862 B15360.93;31772 B15360.123;33748 B15360.94;32845 B15360.138;35420 B15360.95;39039 B15360.124;39704 B15360.96;38187 B15360.147;38667 B15360.101;39946 B15360.127;40509 B15360.102;43977 B15360.140;44111 B15360.103;44406 B15360.128;44523 B15360.104;39007 B15360.148;41098 B15360.109;45205 B15360.131;45270 B15360.110;41339 B15360.142;41787 B15360.111;45494 B15360.132;45585 B15360.112;45659 B15360.149;45703 B15360.117;45892 B15360.135;45976 B15360.118;45870 B15360.144;46059 B15360.119;46099 B15360.136;46158 B15360.120"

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

noncomputable def row12 : WeightedRow := ⟨mkRat (-196799) 33554432, degreeTerms% "13170 1;13172 -1;26816 -1;28862 -1;31772 -1;33748 -1;32845 -1;35420 -1;39039 -1;39704 -1;38187 -1;38667 -1;39946 -1;40509 -1;43977 -1;44111 -1;44406 -1;44523 -1;39007 -1;41098 -1;45205 -1;45270 -1;41339 -1;41787 -1;45494 -1;45585 -1;45659 -1;45703 -1;45892 -1;45976 -1;45870 -1;46059 -1;46099 -1;46158 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13170 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-287817) 33554432, degreeTerms% "13170 1;13171 -1;30904 -1;32497 -1;43864 -1;44869 -1;33003 -1;35563 -1;44951 -1;45038 -1;39007 -2;41098 -2;45205 -2;45270 -2;41339 -2;41787 -2;45494 -2;45585 -2;45659 -1;45703 -1;45892 -1;45976 -1;45870 -1;46059 -1;46099 -1;46158 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13171 B15360.88;30904 B15360.150;32497 B15360.105;43864 B15360.129;44869 B15360.106;33003 B15360.141;35563 B15360.107;44951 B15360.130;45038 B15360.108;39007 B15360.148;41098 B15360.109;45205 B15360.131;45270 B15360.110;41339 B15360.142;41787 B15360.111;45494 B15360.132;45585 B15360.112;39007 B15360.151;41098 B15360.113;45205 B15360.133;45270 B15360.114;41339 B15360.143;41787 B15360.115;45494 B15360.134;45585 B15360.116;45659 B15360.149;45703 B15360.117;45892 B15360.135;45976 B15360.118;45870 B15360.144;46059 B15360.119;46099 B15360.136;46158 B15360.120"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13176 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1785233) 67108864, degreeTerms% "13176 1;13182 -1;22442 -1;23877 -1;25543 -1;33024 -1;28858 -1;33749 -1;35416 -1;39705 -1;28863 -1;33752 -1;35418 -1;39707 -1;38669 -1;40511 -1;44112 -1;44525 -1;32499 -1;44872 -1;35560 -1;45033 -1;41093 -1;45273 -1;41780 -1;45586 -1;41097 -1;45275 -1;41783 -1;45587 -1;45704 -1;45977 -1;46060 -1;46159 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13182 B15360.88;22442 B15360.89;23877 B15360.90;25543 B15360.91;33024 B15360.92;28858 B15360.93;33749 B15360.94;35416 B15360.95;39705 B15360.96;28863 B15360.97;33752 B15360.98;35418 B15360.99;39707 B15360.100;38669 B15360.101;40511 B15360.102;44112 B15360.103;44525 B15360.104;32499 B15360.105;44872 B15360.106;35560 B15360.107;45033 B15360.108;41093 B15360.109;45273 B15360.110;41780 B15360.111;45586 B15360.112;41097 B15360.113;45275 B15360.114;41783 B15360.115;45587 B15360.116;45704 B15360.117;45977 B15360.118;46060 B15360.119;46159 B15360.120"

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
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13176 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-989851) 67108864, degreeTerms% "13176 1;13181 -1;23287 -1;23877 -1;31705 -1;33024 -1;31777 -1;33749 -1;39040 -1;39705 -1;31780 -1;33752 -1;39042 -1;39707 -1;39951 -1;40511 -1;44408 -1;44525 -1;43880 -1;44872 -1;44938 -1;45033 -1;45199 -1;45273 -1;45486 -1;45586 -1;45203 -1;45275 -1;45489 -1;45587 -1;45893 -1;45977 -1;46100 -1;46159 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13181 B15360.88;23287 B15360.121;23877 B15360.90;31705 B15360.122;33024 B15360.92;31777 B15360.123;33749 B15360.94;39040 B15360.124;39705 B15360.96;31780 B15360.125;33752 B15360.98;39042 B15360.126;39707 B15360.100;39951 B15360.127;40511 B15360.102;44408 B15360.128;44525 B15360.104;43880 B15360.129;44872 B15360.106;44938 B15360.162;45033 B15360.108;45199 B15360.131;45273 B15360.110;45486 B15360.132;45586 B15360.112;45203 B15360.133;45275 B15360.114;45489 B15360.134;45587 B15360.116;45893 B15360.135;45977 B15360.118;46100 B15360.136;46159 B15360.120"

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

end EN.Certificate.ReplayDegreeRows.Rows15440
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15456

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13176 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-224215) 8388608, degreeTerms% "13176 1;13180 -1;24384 -1;25543 -1;31705 -1;33024 -1;32782 -1;35416 -1;39040 -1;39705 -1;32812 -1;35418 -1;39042 -1;39707 -1;43978 -1;44112 -1;44408 -1;44525 -1;32977 -1;35560 -1;44938 -1;45033 -1;41283 -1;41780 -1;45486 -1;45586 -1;41313 -1;41783 -1;45489 -1;45587 -1;45839 -1;46060 -1;46100 -1;46159 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13180 B15360.88;24384 B15360.137;25543 B15360.91;31705 B15360.122;33024 B15360.92;32782 B15360.138;35416 B15360.95;39040 B15360.124;39705 B15360.96;32812 B15360.139;35418 B15360.99;39042 B15360.126;39707 B15360.100;43978 B15360.140;44112 B15360.103;44408 B15360.128;44525 B15360.104;32977 B15360.141;35560 B15360.107;44938 B15360.162;45033 B15360.108;41283 B15360.142;41780 B15360.111;45486 B15360.132;45586 B15360.112;41313 B15360.143;41783 B15360.115;45489 B15360.134;45587 B15360.116;45839 B15360.144;46060 B15360.119;46100 B15360.136;46159 B15360.120"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13176 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1499667) 67108864, degreeTerms% "13176 1;13179 -1;26787 -1;28858 -1;31777 -1;33749 -1;32782 -1;35416 -1;39040 -1;39705 -1;38189 -1;38669 -1;39951 -1;40511 -1;43978 -1;44112 -1;44408 -1;44525 -1;38973 -1;41093 -1;45199 -1;45273 -1;41283 -1;41780 -1;45486 -1;45586 -1;45656 -1;45704 -1;45893 -1;45977 -1;45839 -1;46060 -1;46100 -1;46159 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13179 B15360.88;26787 B15360.146;28858 B15360.93;31777 B15360.123;33749 B15360.94;32782 B15360.138;35416 B15360.95;39040 B15360.124;39705 B15360.96;38189 B15360.147;38669 B15360.101;39951 B15360.127;40511 B15360.102;43978 B15360.140;44112 B15360.103;44408 B15360.128;44525 B15360.104;38973 B15360.148;41093 B15360.109;45199 B15360.131;45273 B15360.110;41283 B15360.142;41780 B15360.111;45486 B15360.132;45586 B15360.112;45656 B15360.149;45704 B15360.117;45893 B15360.135;45977 B15360.118;45839 B15360.144;46060 B15360.119;46100 B15360.136;46159 B15360.120"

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

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13176 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1770905) 67108864, degreeTerms% "13176 1;13178 -1;26817 -1;28863 -1;31780 -1;33752 -1;32812 -1;35418 -1;39042 -1;39707 -1;38189 -1;38669 -1;39951 -1;40511 -1;43978 -1;44112 -1;44408 -1;44525 -1;39025 -1;41097 -1;45203 -1;45275 -1;41313 -1;41783 -1;45489 -1;45587 -1;45656 -1;45704 -1;45893 -1;45977 -1;45839 -1;46060 -1;46100 -1;46159 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13178 B15360.88;26817 B15360.161;28863 B15360.97;31780 B15360.125;33752 B15360.98;32812 B15360.139;35418 B15360.99;39042 B15360.126;39707 B15360.100;38189 B15360.147;38669 B15360.101;39951 B15360.127;40511 B15360.102;43978 B15360.140;44112 B15360.103;44408 B15360.128;44525 B15360.104;39025 B15360.151;41097 B15360.113;45203 B15360.133;45275 B15360.114;41313 B15360.143;41783 B15360.115;45489 B15360.134;45587 B15360.116;45656 B15360.149;45704 B15360.117;45893 B15360.135;45977 B15360.118;45839 B15360.144;46060 B15360.119;46100 B15360.136;46159 B15360.120"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13176 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-952327) 33554432, degreeTerms% "13176 1;13177 -1;30929 -1;32499 -1;43880 -1;44872 -1;32977 -1;35560 -1;44938 -1;45033 -1;38973 -1;41093 -1;45199 -1;45273 -1;41283 -1;41780 -1;45486 -1;45586 -1;39025 -1;41097 -1;45203 -1;45275 -1;41313 -1;41783 -1;45489 -1;45587 -1;45656 -1;45704 -1;45893 -1;45977 -1;45839 -1;46060 -1;46100 -1;46159 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13177 B15360.88;30929 B15360.150;32499 B15360.105;43880 B15360.129;44872 B15360.106;32977 B15360.141;35560 B15360.107;44938 B15360.162;45033 B15360.108;38973 B15360.148;41093 B15360.109;45199 B15360.131;45273 B15360.110;41283 B15360.142;41780 B15360.111;45486 B15360.132;45586 B15360.112;39025 B15360.151;41097 B15360.113;45203 B15360.133;45275 B15360.114;41313 B15360.143;41783 B15360.115;45489 B15360.134;45587 B15360.116;45656 B15360.149;45704 B15360.117;45893 B15360.135;45977 B15360.118;45839 B15360.144;46060 B15360.119;46100 B15360.136;46159 B15360.120"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13183 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-103629) 16777216, degreeTerms% "13183 1;13188 -1;22443 -1;23878 -1;25546 -1;33026 -1;28859 -2;33750 -2;35419 -2;39709 -2;38668 -1;40510 -1;44113 -1;44526 -1;32501 -1;44873 -1;35565 -1;45036 -1;41095 -2;45274 -2;41785 -2;45588 -2;45705 -1;45978 -1;46061 -1;46160 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13188 B15360.88;22443 B15360.89;23878 B15360.90;25546 B15360.91;33026 B15360.92;28859 B15360.93;33750 B15360.94;35419 B15360.95;39709 B15360.96;28859 B15360.97;33750 B15360.98;35419 B15360.99;39709 B15360.100;38668 B15360.101;40510 B15360.102;44113 B15360.103;44526 B15360.104;32501 B15360.105;44873 B15360.106;35565 B15360.107;45036 B15360.108;41095 B15360.109;45274 B15360.110;41785 B15360.111;45588 B15360.112;41095 B15360.113;45274 B15360.114;41785 B15360.115;45588 B15360.116;45705 B15360.117;45978 B15360.118;46061 B15360.119;46160 B15360.120"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13183 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (221729) 33554432, degreeTerms% "13183 1;13187 -1;23288 -1;23878 -1;31707 -1;33026 -1;31778 -2;33750 -2;39044 -2;39709 -2;39950 -1;40510 -1;44410 -1;44526 -1;43881 -1;44873 -1;44949 -1;45036 -1;45201 -2;45274 -2;45491 -2;45588 -2;45894 -1;45978 -1;46101 -1;46160 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13187 B15360.88;23288 B15360.121;23878 B15360.90;31707 B15360.122;33026 B15360.92;31778 B15360.123;33750 B15360.94;39044 B15360.124;39709 B15360.96;31778 B15360.125;33750 B15360.98;39044 B15360.126;39709 B15360.100;39950 B15360.127;40510 B15360.102;44410 B15360.128;44526 B15360.104;43881 B15360.129;44873 B15360.106;44949 B15360.130;45036 B15360.108;45201 B15360.131;45274 B15360.110;45491 B15360.132;45588 B15360.112;45201 B15360.133;45274 B15360.114;45491 B15360.134;45588 B15360.116;45894 B15360.135;45978 B15360.118;46101 B15360.136;46160 B15360.120"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13183 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-169079) 33554432, degreeTerms% "13183 1;13186 -1;24400 -1;25546 -1;31707 -1;33026 -1;32833 -2;35419 -2;39044 -2;39709 -2;43980 -1;44113 -1;44410 -1;44526 -1;33014 -1;35565 -1;44949 -1;45036 -1;41337 -2;41785 -2;45491 -2;45588 -2;45872 -1;46061 -1;46101 -1;46160 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13186 B15360.88;24400 B15360.137;25546 B15360.91;31707 B15360.122;33026 B15360.92;32833 B15360.138;35419 B15360.95;39044 B15360.124;39709 B15360.96;32833 B15360.139;35419 B15360.99;39044 B15360.126;39709 B15360.100;43980 B15360.140;44113 B15360.103;44410 B15360.128;44526 B15360.104;33014 B15360.141;35565 B15360.107;44949 B15360.130;45036 B15360.108;41337 B15360.142;41785 B15360.111;45491 B15360.132;45588 B15360.112;41337 B15360.143;41785 B15360.115;45491 B15360.134;45588 B15360.116;45872 B15360.144;46061 B15360.119;46101 B15360.136;46160 B15360.120"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13183 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-30091) 16777216, degreeTerms% "13183 1;13185 -1;26796 -1;28859 -1;31778 -1;33750 -1;32833 -1;35419 -1;39044 -1;39709 -1;38188 -1;38668 -1;39950 -1;40510 -1;43980 -1;44113 -1;44410 -1;44526 -1;38983 -1;41095 -1;45201 -1;45274 -1;41337 -1;41785 -1;45491 -1;45588 -1;45661 -1;45705 -1;45894 -1;45978 -1;45872 -1;46061 -1;46101 -1;46160 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13185 B15360.145;26796 B15360.146;28859 B15360.93;31778 B15360.123;33750 B15360.94;32833 B15360.138;35419 B15360.95;39044 B15360.124;39709 B15360.96;38188 B15360.147;38668 B15360.101;39950 B15360.127;40510 B15360.102;43980 B15360.140;44113 B15360.103;44410 B15360.128;44526 B15360.104;38983 B15360.148;41095 B15360.109;45201 B15360.131;45274 B15360.110;41337 B15360.142;41785 B15360.111;45491 B15360.132;45588 B15360.112;45661 B15360.149;45705 B15360.117;45894 B15360.135;45978 B15360.118;45872 B15360.144;46061 B15360.119;46101 B15360.136;46160 B15360.120"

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

noncomputable def row8 : WeightedRow := ⟨mkRat (-30091) 16777216, degreeTerms% "13183 1;13185 -1;26796 -1;28859 -1;31778 -1;33750 -1;32833 -1;35419 -1;39044 -1;39709 -1;38188 -1;38668 -1;39950 -1;40510 -1;43980 -1;44113 -1;44410 -1;44526 -1;38983 -1;41095 -1;45201 -1;45274 -1;41337 -1;41785 -1;45491 -1;45588 -1;45661 -1;45705 -1;45894 -1;45978 -1;45872 -1;46061 -1;46101 -1;46160 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13183 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-180655) 16777216, degreeTerms% "13183 1;13184 -1;30931 -1;32501 -1;43881 -1;44873 -1;33014 -1;35565 -1;44949 -1;45036 -1;38983 -2;41095 -2;45201 -2;45274 -2;41337 -2;41785 -2;45491 -2;45588 -2;45661 -1;45705 -1;45894 -1;45978 -1;45872 -1;46061 -1;46101 -1;46160 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13184 B15360.88;30931 B15360.150;32501 B15360.105;43881 B15360.129;44873 B15360.106;33014 B15360.141;35565 B15360.107;44949 B15360.130;45036 B15360.108;38983 B15360.148;41095 B15360.109;45201 B15360.131;45274 B15360.110;41337 B15360.142;41785 B15360.111;45491 B15360.132;45588 B15360.112;38983 B15360.151;41095 B15360.113;45201 B15360.133;45274 B15360.114;41337 B15360.143;41785 B15360.115;45491 B15360.134;45588 B15360.116;45661 B15360.149;45705 B15360.117;45894 B15360.135;45978 B15360.118;45872 B15360.144;46061 B15360.119;46101 B15360.136;46160 B15360.120"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13189 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-850651) 33554432, degreeTerms% "13189 1;13194 -1;22444 -1;23879 -1;25528 -1;33027 -1;28864 -2;33765 -2;35394 -2;39710 -2;38683 -1;40521 -1;44114 -1;44527 -1;32476 -1;44865 -1;35535 -1;45011 -1;41070 -2;45262 -2;41728 -2;45561 -2;45686 -1;45979 -1;46040 -1;46161 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13194 B15360.88;22444 B15360.89;23879 B15360.90;25528 B15360.91;33027 B15360.92;28864 B15360.93;33765 B15360.94;35394 B15360.95;39710 B15360.96;28864 B15360.97;33765 B15360.98;35394 B15360.99;39710 B15360.100;38683 B15360.101;40521 B15360.102;44114 B15360.103;44527 B15360.104;32476 B15360.105;44865 B15360.163;35535 B15360.107;45011 B15360.108;41070 B15360.152;45262 B15360.153;41728 B15360.111;45561 B15360.154;41070 B15360.155;45262 B15360.156;41728 B15360.115;45561 B15360.157;45686 B15360.158;45979 B15360.118;46040 B15360.159;46161 B15360.120"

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
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13189 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1546853) 67108864, degreeTerms% "13189 1;13193 -1;23310 -1;23879 -1;31716 -1;33027 -1;31819 -2;33765 -2;39045 -2;39710 -2;39986 -1;40521 -1;44411 -1;44527 -1;43908 -1;44865 -1;44926 -1;45011 -1;45184 -2;45262 -2;45456 -2;45561 -2;45895 -1;45979 -1;46102 -1;46161 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13193 B15360.88;23310 B15360.121;23879 B15360.90;31716 B15360.122;33027 B15360.92;31819 B15360.123;33765 B15360.94;39045 B15360.124;39710 B15360.96;31819 B15360.125;33765 B15360.98;39045 B15360.126;39710 B15360.100;39986 B15360.127;40521 B15360.102;44411 B15360.128;44527 B15360.104;43908 B15360.129;44865 B15360.163;44926 B15360.130;45011 B15360.108;45184 B15360.131;45262 B15360.153;45456 B15360.132;45561 B15360.154;45184 B15360.133;45262 B15360.156;45456 B15360.134;45561 B15360.157;45895 B15360.135;45979 B15360.118;46102 B15360.136;46161 B15360.120"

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
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13189 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-335917) 16777216, degreeTerms% "13189 1;13192 -1;24364 -1;25528 -1;31716 -1;33027 -1;32786 -2;35394 -2;39045 -2;39710 -2;43982 -1;44114 -1;44411 -1;44527 -1;32958 -1;35535 -1;44926 -1;45011 -1;41264 -2;41728 -2;45456 -2;45561 -2;45812 -1;46040 -1;46102 -1;46161 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13192 B15360.88;24364 B15360.137;25528 B15360.91;31716 B15360.122;33027 B15360.92;32786 B15360.138;35394 B15360.95;39045 B15360.124;39710 B15360.96;32786 B15360.139;35394 B15360.99;39045 B15360.126;39710 B15360.100;43982 B15360.140;44114 B15360.103;44411 B15360.128;44527 B15360.104;32958 B15360.141;35535 B15360.107;44926 B15360.130;45011 B15360.108;41264 B15360.142;41728 B15360.111;45456 B15360.132;45561 B15360.154;41264 B15360.143;41728 B15360.115;45456 B15360.134;45561 B15360.157;45812 B15360.144;46040 B15360.159;46102 B15360.136;46161 B15360.120"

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
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13189 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1440869) 67108864, degreeTerms% "13189 1;13191 -1;26818 -1;28864 -1;31819 -1;33765 -1;32786 -1;35394 -1;39045 -1;39710 -1;38202 -1;38683 -1;39986 -1;40521 -1;43982 -1;44114 -1;44411 -1;44527 -1;39017 -1;41070 -1;45184 -1;45262 -1;41264 -1;41728 -1;45456 -1;45561 -1;45625 -1;45686 -1;45895 -1;45979 -1;45812 -1;46040 -1;46102 -1;46161 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13191 B15360.145;26818 B15360.146;28864 B15360.93;31819 B15360.123;33765 B15360.94;32786 B15360.138;35394 B15360.95;39045 B15360.124;39710 B15360.96;38202 B15360.147;38683 B15360.101;39986 B15360.127;40521 B15360.102;43982 B15360.140;44114 B15360.103;44411 B15360.128;44527 B15360.104;39017 B15360.148;41070 B15360.152;45184 B15360.131;45262 B15360.153;41264 B15360.142;41728 B15360.111;45456 B15360.132;45561 B15360.154;45625 B15360.149;45686 B15360.158;45895 B15360.135;45979 B15360.118;45812 B15360.144;46040 B15360.159;46102 B15360.136;46161 B15360.120"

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

noncomputable def row14 : WeightedRow := ⟨mkRat (-1440869) 67108864, degreeTerms% "13189 1;13191 -1;26818 -1;28864 -1;31819 -1;33765 -1;32786 -1;35394 -1;39045 -1;39710 -1;38202 -1;38683 -1;39986 -1;40521 -1;43982 -1;44114 -1;44411 -1;44527 -1;39017 -1;41070 -1;45184 -1;45262 -1;41264 -1;41728 -1;45456 -1;45561 -1;45625 -1;45686 -1;45895 -1;45979 -1;45812 -1;46040 -1;46102 -1;46161 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13189 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1447609) 67108864, degreeTerms% "13189 1;13190 -1;30915 -1;32476 -1;43908 -1;44865 -1;32958 -1;35535 -1;44926 -1;45011 -1;39017 -2;41070 -2;45184 -2;45262 -2;41264 -2;41728 -2;45456 -2;45561 -2;45625 -1;45686 -1;45895 -1;45979 -1;45812 -1;46040 -1;46102 -1;46161 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13190 B15360.88;30915 B15360.150;32476 B15360.105;43908 B15360.129;44865 B15360.163;32958 B15360.141;35535 B15360.107;44926 B15360.130;45011 B15360.108;39017 B15360.148;41070 B15360.152;45184 B15360.131;45262 B15360.153;41264 B15360.142;41728 B15360.111;45456 B15360.132;45561 B15360.154;39017 B15360.151;41070 B15360.155;45184 B15360.133;45262 B15360.156;41264 B15360.143;41728 B15360.115;45456 B15360.134;45561 B15360.157;45625 B15360.149;45686 B15360.158;45895 B15360.135;45979 B15360.118;45812 B15360.144;46040 B15360.159;46102 B15360.136;46161 B15360.120"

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

end EN.Certificate.ReplayDegreeRows.Rows15456
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows15472

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13195 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-308627) 33554432, degreeTerms% "13195 1;13201 -1;22445 -1;23880 -1;25530 -1;33028 -1;28843 -1;33754 -1;35395 -1;39711 -1;28865 -1;33766 -1;35398 -1;39713 -1;38673 -1;40514 -1;44115 -1;44529 -1;32477 -1;44866 -1;35537 -1;45012 -1;41071 -1;45263 -1;41729 -1;45562 -1;41075 -1;45267 -1;41733 -1;45566 -1;45689 -1;45980 -1;46043 -1;46162 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13201 B15360.88;22445 B15360.89;23880 B15360.90;25530 B15360.91;33028 B15360.92;28843 B15360.93;33754 B15360.94;35395 B15360.95;39711 B15360.96;28865 B15360.97;33766 B15360.98;35398 B15360.99;39713 B15360.100;38673 B15360.101;40514 B15360.102;44115 B15360.103;44529 B15360.104;32477 B15360.105;44866 B15360.163;35537 B15360.107;45012 B15360.108;41071 B15360.152;45263 B15360.160;41729 B15360.111;45562 B15360.154;41075 B15360.155;45267 B15360.156;41733 B15360.115;45566 B15360.157;45689 B15360.158;45980 B15360.118;46043 B15360.159;46162 B15360.120"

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
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13195 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1553163) 67108864, degreeTerms% "13195 1;13200 -1;23311 -1;23880 -1;31717 -1;33028 -1;31812 -1;33754 -1;39046 -1;39711 -1;31820 -1;33766 -1;39047 -1;39713 -1;39979 -1;40514 -1;44412 -1;44529 -1;43909 -1;44866 -1;44927 -1;45012 -1;45172 -1;45263 -1;45457 -1;45562 -1;45187 -1;45267 -1;45460 -1;45566 -1;45896 -1;45980 -1;46103 -1;46162 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13200 B15360.88;23311 B15360.121;23880 B15360.90;31717 B15360.122;33028 B15360.92;31812 B15360.123;33754 B15360.94;39046 B15360.124;39711 B15360.96;31820 B15360.125;33766 B15360.98;39047 B15360.126;39713 B15360.100;39979 B15360.127;40514 B15360.102;44412 B15360.128;44529 B15360.104;43909 B15360.129;44866 B15360.163;44927 B15360.130;45012 B15360.108;45172 B15360.131;45263 B15360.160;45457 B15360.132;45562 B15360.154;45187 B15360.133;45267 B15360.156;45460 B15360.134;45566 B15360.157;45896 B15360.135;45980 B15360.118;46103 B15360.136;46162 B15360.120"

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
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13195 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-8893) 524288, degreeTerms% "13195 1;13199 -1;24369 -1;25530 -1;31717 -1;33028 -1;32790 -1;35395 -1;39046 -1;39711 -1;32795 -1;35398 -1;39047 -1;39713 -1;43983 -1;44115 -1;44412 -1;44529 -1;32965 -1;35537 -1;44927 -1;45012 -1;41269 -1;41729 -1;45457 -1;45562 -1;41272 -1;41733 -1;45460 -1;45566 -1;45817 -1;46043 -1;46103 -1;46162 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13199 B15360.88;24369 B15360.137;25530 B15360.91;31717 B15360.122;33028 B15360.92;32790 B15360.138;35395 B15360.95;39046 B15360.124;39711 B15360.96;32795 B15360.139;35398 B15360.99;39047 B15360.126;39713 B15360.100;43983 B15360.140;44115 B15360.103;44412 B15360.128;44529 B15360.104;32965 B15360.141;35537 B15360.107;44927 B15360.130;45012 B15360.108;41269 B15360.142;41729 B15360.111;45457 B15360.132;45562 B15360.154;41272 B15360.143;41733 B15360.115;45460 B15360.134;45566 B15360.157;45817 B15360.144;46043 B15360.159;46103 B15360.136;46162 B15360.120"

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
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13195 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-318495) 16777216, degreeTerms% "13195 1;13198 -1;26778 -1;28843 -1;31812 -1;33754 -1;32790 -1;35395 -1;39046 -1;39711 -1;38193 -1;38673 -1;39979 -1;40514 -1;43983 -1;44115 -1;44412 -1;44529 -1;38961 -1;41071 -1;45172 -1;45263 -1;41269 -1;41729 -1;45457 -1;45562 -1;45627 -1;45689 -1;45896 -1;45980 -1;45817 -1;46043 -1;46103 -1;46162 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13198 B15360.88;26778 B15360.146;28843 B15360.93;31812 B15360.123;33754 B15360.94;32790 B15360.138;35395 B15360.95;39046 B15360.124;39711 B15360.96;38193 B15360.147;38673 B15360.101;39979 B15360.127;40514 B15360.102;43983 B15360.140;44115 B15360.103;44412 B15360.128;44529 B15360.104;38961 B15360.148;41071 B15360.152;45172 B15360.131;45263 B15360.160;41269 B15360.142;41729 B15360.111;45457 B15360.132;45562 B15360.154;45627 B15360.149;45689 B15360.158;45896 B15360.135;45980 B15360.118;45817 B15360.144;46043 B15360.159;46103 B15360.136;46162 B15360.120"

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
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13195 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1010293) 67108864, degreeTerms% "13195 1;13197 -1;26819 -1;28865 -1;31820 -1;33766 -1;32795 -1;35398 -1;39047 -1;39713 -1;38193 -1;38673 -1;39979 -1;40514 -1;43983 -1;44115 -1;44412 -1;44529 -1;39019 -1;41075 -1;45187 -1;45267 -1;41272 -1;41733 -1;45460 -1;45566 -1;45627 -1;45689 -1;45896 -1;45980 -1;45817 -1;46043 -1;46103 -1;46162 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13197 B15360.88;26819 B15360.161;28865 B15360.97;31820 B15360.125;33766 B15360.98;32795 B15360.139;35398 B15360.99;39047 B15360.126;39713 B15360.100;38193 B15360.147;38673 B15360.101;39979 B15360.127;40514 B15360.102;43983 B15360.140;44115 B15360.103;44412 B15360.128;44529 B15360.104;39019 B15360.151;41075 B15360.155;45187 B15360.133;45267 B15360.156;41272 B15360.143;41733 B15360.115;45460 B15360.134;45566 B15360.157;45627 B15360.149;45689 B15360.158;45896 B15360.135;45980 B15360.118;45817 B15360.144;46043 B15360.159;46103 B15360.136;46162 B15360.120"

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
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13195 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-788641) 67108864, degreeTerms% "13195 1;13196 -1;30916 -1;32477 -1;43909 -1;44866 -1;32965 -1;35537 -1;44927 -1;45012 -1;38961 -1;41071 -1;45172 -1;45263 -1;41269 -1;41729 -1;45457 -1;45562 -1;39019 -1;41075 -1;45187 -1;45267 -1;41272 -1;41733 -1;45460 -1;45566 -1;45627 -1;45689 -1;45896 -1;45980 -1;45817 -1;46043 -1;46103 -1;46162 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13196 B15360.88;30916 B15360.150;32477 B15360.105;43909 B15360.129;44866 B15360.163;32965 B15360.141;35537 B15360.107;44927 B15360.130;45012 B15360.108;38961 B15360.148;41071 B15360.152;45172 B15360.131;45263 B15360.160;41269 B15360.142;41729 B15360.111;45457 B15360.132;45562 B15360.154;39019 B15360.151;41075 B15360.155;45187 B15360.133;45267 B15360.156;41272 B15360.143;41733 B15360.115;45460 B15360.134;45566 B15360.157;45627 B15360.149;45689 B15360.158;45896 B15360.135;45980 B15360.118;45817 B15360.144;46043 B15360.159;46103 B15360.136;46162 B15360.120"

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
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13202 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-695363) 67108864, degreeTerms% "13202 1;13207 -1;22446 -1;23881 -1;25531 -1;33030 -1;28866 -2;33768 -2;35397 -2;39714 -2;38685 -1;40523 -1;44116 -1;44530 -1;32467 -1;44868 -1;35536 -1;45014 -1;41072 -2;45266 -2;41730 -2;45565 -2;45687 -1;45981 -1;46041 -1;46163 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13207 B15360.88;22446 B15360.89;23881 B15360.90;25531 B15360.91;33030 B15360.92;28866 B15360.93;33768 B15360.94;35397 B15360.95;39714 B15360.96;28866 B15360.97;33768 B15360.98;35397 B15360.99;39714 B15360.100;38685 B15360.101;40523 B15360.102;44116 B15360.103;44530 B15360.104;32467 B15360.105;44868 B15360.163;35536 B15360.107;45014 B15360.108;41072 B15360.152;45266 B15360.153;41730 B15360.111;45565 B15360.154;41072 B15360.155;45266 B15360.156;41730 B15360.115;45565 B15360.157;45687 B15360.158;45981 B15360.118;46041 B15360.159;46163 B15360.120"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13202 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2073121) 67108864, degreeTerms% "13202 1;13206 -1;23312 -1;23881 -1;31718 -1;33030 -1;31821 -2;33768 -2;39048 -2;39714 -2;39987 -1;40523 -1;44413 -1;44530 -1;43899 -1;44868 -1;44929 -1;45014 -1;45186 -2;45266 -2;45459 -2;45565 -2;45897 -1;45981 -1;46104 -1;46163 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13206 B15360.88;23312 B15360.121;23881 B15360.90;31718 B15360.122;33030 B15360.92;31821 B15360.123;33768 B15360.94;39048 B15360.124;39714 B15360.96;31821 B15360.125;33768 B15360.98;39048 B15360.126;39714 B15360.100;39987 B15360.127;40523 B15360.102;44413 B15360.128;44530 B15360.104;43899 B15360.129;44868 B15360.163;44929 B15360.130;45014 B15360.108;45186 B15360.131;45266 B15360.153;45459 B15360.132;45565 B15360.154;45186 B15360.133;45266 B15360.156;45459 B15360.134;45565 B15360.157;45897 B15360.135;45981 B15360.118;46104 B15360.136;46163 B15360.120"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13202 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-363295) 33554432, degreeTerms% "13202 1;13205 -1;24370 -1;25531 -1;31718 -1;33030 -1;32794 -2;35397 -2;39048 -2;39714 -2;43984 -1;44116 -1;44413 -1;44530 -1;32962 -1;35536 -1;44929 -1;45014 -1;41270 -2;41730 -2;45459 -2;45565 -2;45816 -1;46041 -1;46104 -1;46163 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13205 B15360.88;24370 B15360.137;25531 B15360.91;31718 B15360.122;33030 B15360.92;32794 B15360.138;35397 B15360.95;39048 B15360.124;39714 B15360.96;32794 B15360.139;35397 B15360.99;39048 B15360.126;39714 B15360.100;43984 B15360.140;44116 B15360.103;44413 B15360.128;44530 B15360.104;32962 B15360.141;35536 B15360.107;44929 B15360.130;45014 B15360.108;41270 B15360.142;41730 B15360.111;45459 B15360.132;45565 B15360.154;41270 B15360.143;41730 B15360.115;45459 B15360.134;45565 B15360.157;45816 B15360.144;46041 B15360.159;46104 B15360.136;46163 B15360.120"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13202 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-128647) 33554432, degreeTerms% "13202 1;13204 -1;26820 -1;28866 -1;31821 -1;33768 -1;32794 -1;35397 -1;39048 -1;39714 -1;38203 -1;38685 -1;39987 -1;40523 -1;43984 -1;44116 -1;44413 -1;44530 -1;38999 -1;41072 -1;45186 -1;45266 -1;41270 -1;41730 -1;45459 -1;45565 -1;45626 -1;45687 -1;45897 -1;45981 -1;45816 -1;46041 -1;46104 -1;46163 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13204 B15360.145;26820 B15360.146;28866 B15360.93;31821 B15360.123;33768 B15360.94;32794 B15360.138;35397 B15360.95;39048 B15360.124;39714 B15360.96;38203 B15360.147;38685 B15360.101;39987 B15360.127;40523 B15360.102;43984 B15360.140;44116 B15360.103;44413 B15360.128;44530 B15360.104;38999 B15360.148;41072 B15360.152;45186 B15360.131;45266 B15360.153;41270 B15360.142;41730 B15360.111;45459 B15360.132;45565 B15360.154;45626 B15360.149;45687 B15360.158;45897 B15360.135;45981 B15360.118;45816 B15360.144;46041 B15360.159;46104 B15360.136;46163 B15360.120"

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

noncomputable def row10 : WeightedRow := ⟨mkRat (-128647) 33554432, degreeTerms% "13202 1;13204 -1;26820 -1;28866 -1;31821 -1;33768 -1;32794 -1;35397 -1;39048 -1;39714 -1;38203 -1;38685 -1;39987 -1;40523 -1;43984 -1;44116 -1;44413 -1;44530 -1;38999 -1;41072 -1;45186 -1;45266 -1;41270 -1;41730 -1;45459 -1;45565 -1;45626 -1;45687 -1;45897 -1;45981 -1;45816 -1;46041 -1;46104 -1;46163 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13202 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-444395) 67108864, degreeTerms% "13202 1;13203 -1;30894 -1;32467 -1;43899 -1;44868 -1;32962 -1;35536 -1;44929 -1;45014 -1;38999 -2;41072 -2;45186 -2;45266 -2;41270 -2;41730 -2;45459 -2;45565 -2;45626 -1;45687 -1;45897 -1;45981 -1;45816 -1;46041 -1;46104 -1;46163 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13203 B15360.88;30894 B15360.150;32467 B15360.105;43899 B15360.129;44868 B15360.163;32962 B15360.141;35536 B15360.107;44929 B15360.130;45014 B15360.108;38999 B15360.148;41072 B15360.152;45186 B15360.131;45266 B15360.153;41270 B15360.142;41730 B15360.111;45459 B15360.132;45565 B15360.154;38999 B15360.151;41072 B15360.155;45186 B15360.133;45266 B15360.156;41270 B15360.143;41730 B15360.115;45459 B15360.134;45565 B15360.157;45626 B15360.149;45687 B15360.158;45897 B15360.135;45981 B15360.118;45816 B15360.144;46041 B15360.159;46104 B15360.136;46163 B15360.120"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13208 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-421889) 33554432, degreeTerms% "13208 1;13213 -1;22448 -1;23882 -1;25533 -1;33031 -1;28871 -2;33769 -2;35400 -2;39715 -2;38686 -1;40524 -1;44117 -1;44531 -1;32483 -1;44870 -1;35540 -1;45016 -1;41077 -2;45269 -2;41736 -2;45569 -2;45692 -1;45985 -1;46047 -1;46167 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13213 B15360.88;22448 B15360.89;23882 B15360.90;25533 B15360.91;33031 B15360.92;28871 B15360.93;33769 B15360.94;35400 B15360.95;39715 B15360.96;28871 B15360.97;33769 B15360.98;35400 B15360.99;39715 B15360.100;38686 B15360.101;40524 B15360.102;44117 B15360.103;44531 B15360.104;32483 B15360.105;44870 B15360.163;35540 B15360.107;45016 B15360.108;41077 B15360.152;45269 B15360.153;41736 B15360.111;45569 B15360.154;41077 B15360.155;45269 B15360.156;41736 B15360.115;45569 B15360.157;45692 B15360.158;45985 B15360.118;46047 B15360.159;46167 B15360.120"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13208 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-754577) 67108864, degreeTerms% "13208 1;13212 -1;23292 -1;23882 -1;31702 -1;33031 -1;31785 -2;33769 -2;39049 -2;39715 -2;39957 -1;40524 -1;44414 -1;44531 -1;43886 -1;44870 -1;44928 -1;45016 -1;45191 -2;45269 -2;45463 -2;45569 -2;45901 -1;45985 -1;46108 -1;46167 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13212 B15360.88;23292 B15360.121;23882 B15360.90;31702 B15360.164;33031 B15360.92;31785 B15360.123;33769 B15360.94;39049 B15360.124;39715 B15360.96;31785 B15360.125;33769 B15360.98;39049 B15360.126;39715 B15360.100;39957 B15360.127;40524 B15360.102;44414 B15360.128;44531 B15360.104;43886 B15360.129;44870 B15360.163;44928 B15360.162;45016 B15360.108;45191 B15360.131;45269 B15360.153;45463 B15360.132;45569 B15360.154;45191 B15360.133;45269 B15360.156;45463 B15360.134;45569 B15360.157;45901 B15360.135;45985 B15360.118;46108 B15360.136;46167 B15360.120"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13208 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-444375) 67108864, degreeTerms% "13208 1;13211 -1;24365 -1;25533 -1;31702 -1;33031 -1;32787 -2;35400 -2;39049 -2;39715 -2;43985 -1;44117 -1;44414 -1;44531 -1;32960 -1;35540 -1;44928 -1;45016 -1;41267 -2;41736 -2;45463 -2;45569 -2;45815 -1;46047 -1;46108 -1;46167 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13211 B15360.88;24365 B15360.137;25533 B15360.91;31702 B15360.164;33031 B15360.92;32787 B15360.138;35400 B15360.95;39049 B15360.124;39715 B15360.96;32787 B15360.139;35400 B15360.99;39049 B15360.126;39715 B15360.100;43985 B15360.140;44117 B15360.103;44414 B15360.128;44531 B15360.104;32960 B15360.141;35540 B15360.107;44928 B15360.162;45016 B15360.108;41267 B15360.142;41736 B15360.111;45463 B15360.132;45569 B15360.154;41267 B15360.143;41736 B15360.115;45463 B15360.134;45569 B15360.157;45815 B15360.144;46047 B15360.159;46108 B15360.136;46167 B15360.120"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨5951, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v13208 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-568129) 67108864, degreeTerms% "13208 1;13210 -1;26821 -1;28871 -1;31785 -1;33769 -1;32787 -1;35400 -1;39049 -1;39715 -1;38204 -1;38686 -1;39957 -1;40524 -1;43985 -1;44117 -1;44414 -1;44531 -1;39020 -1;41077 -1;45191 -1;45269 -1;41267 -1;41736 -1;45463 -1;45569 -1;45630 -1;45692 -1;45901 -1;45985 -1;45815 -1;46047 -1;46108 -1;46167 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "13210 B15360.145;26821 B15360.146;28871 B15360.93;31785 B15360.123;33769 B15360.94;32787 B15360.138;35400 B15360.95;39049 B15360.124;39715 B15360.96;38204 B15360.147;38686 B15360.101;39957 B15360.127;40524 B15360.102;43985 B15360.140;44117 B15360.103;44414 B15360.128;44531 B15360.104;39020 B15360.148;41077 B15360.152;45191 B15360.131;45269 B15360.153;41267 B15360.142;41736 B15360.111;45463 B15360.132;45569 B15360.154;45630 B15360.149;45692 B15360.158;45901 B15360.135;45985 B15360.118;45815 B15360.144;46047 B15360.159;46108 B15360.136;46167 B15360.120"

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

end EN.Certificate.ReplayDegreeRows.Rows15472
end
