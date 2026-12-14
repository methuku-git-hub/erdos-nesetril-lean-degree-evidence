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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows12096
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887
public import ENReplay.Keys.P019
public import ENReplay.Keys.P032
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P050
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P057
public import ENReplay.Keys.P061
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows12160

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10051 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-700555) 67108864, degreeTerms% "10051 1;10052 -1;26582 -1;27701 -1;32276 -1;32476 -1;29182 -1;29866 -1;33452 -1;33753 -1;32771 -1;35117 -1;38544 -1;38671 -1;37349 -1;37461 -1;39527 -1;39723 -1;38826 -1;40900 -1;40992 -1;41070 -1;41004 -1;41083 -1;41355 -1;41412 -1;41174 -1;41469 -1;41637 -1;41742 -1;41650 -1;41755 -1;41833 -1;41873 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10052 B12096.75;26582 B12096.138;27701 B12096.92;32276 B12096.116;32476 B12096.93;29182 B12096.128;29866 B12096.94;33452 B12096.117;33753 B12096.95;32771 B12096.134;35117 B12096.96;38544 B12096.118;38671 B12096.97;37349 B12096.129;37461 B12096.98;39527 B12096.119;39723 B12096.99;38826 B12096.137;40900 B12096.100;40992 B12096.120;41070 B12096.101;41004 B12096.130;41083 B12096.102;41355 B12096.121;41412 B12096.103;41174 B12096.135;41469 B12096.104;41637 B12096.122;41742 B12096.105;41650 B12096.131;41755 B12096.106;41833 B12096.123;41873 B12096.107"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10058 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-469675) 33554432, degreeTerms% "10058 1;10062 -1;18344 -1;20315 -2;21230 -1;25025 -1;28842 -2;31593 -1;27692 -2;29859 -2;32467 -2;33741 -2;35106 -2;37442 -2;38662 -2;39698 -2;40901 -1;41072 -2;41413 -1;41470 -1;41743 -2;41874 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10062 B12096.139;18344 B12096.76;20315 B12096.77;20315 B12096.78;21230 B12096.79;25025 B12096.80;28842 B12096.81;28842 B12096.82;31593 B12096.83;27692 B12096.84;29859 B12096.85;32467 B12096.86;33741 B12096.87;35106 B12096.88;37442 B12096.140;38662 B12096.90;39698 B12096.91;27692 B12096.92;32467 B12096.93;29859 B12096.94;33741 B12096.95;35106 B12096.96;38662 B12096.97;37442 B12096.98;39698 B12096.99;40901 B12096.100;41072 B12096.101;41072 B12096.102;41413 B12096.103;41470 B12096.104;41743 B12096.105;41743 B12096.106;41874 B12096.107"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10058 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (243879) 67108864, degreeTerms% "10058 1;10061 -1;19554 -1;20315 -1;21132 -1;21230 -1;28368 -1;28842 -1;31474 -1;31593 -1;29142 -1;29859 -1;33441 -2;33741 -2;37319 -1;37442 -1;39515 -2;39698 -2;32266 -1;32467 -1;38533 -1;38662 -1;40993 -1;41072 -1;41356 -1;41413 -1;41638 -1;41743 -1;41834 -1;41874 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10061 B12096.139;19554 B12096.108;20315 B12096.77;21132 B12096.109;21230 B12096.79;28368 B12096.110;28842 B12096.81;31474 B12096.111;31593 B12096.83;29142 B12096.112;29859 B12096.85;33441 B12096.113;33741 B12096.87;37319 B12096.114;37442 B12096.140;39515 B12096.115;39698 B12096.91;32266 B12096.116;32467 B12096.93;33441 B12096.117;33741 B12096.95;38533 B12096.118;38662 B12096.97;39515 B12096.119;39698 B12096.99;40993 B12096.120;41072 B12096.101;41356 B12096.121;41413 B12096.103;41638 B12096.122;41743 B12096.105;41834 B12096.123;41874 B12096.107"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10058 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (243879) 67108864, degreeTerms% "10058 1;10061 -1;19554 -1;20315 -1;21132 -1;21230 -1;28368 -1;28842 -1;31474 -1;31593 -1;32266 -1;32467 -1;33441 -2;33741 -2;38533 -1;38662 -1;39515 -2;39698 -2;29142 -1;29859 -1;37319 -1;37442 -1;40993 -1;41072 -1;41356 -1;41413 -1;41638 -1;41743 -1;41834 -1;41874 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10061 B12096.139;19554 B12096.108;20315 B12096.77;21132 B12096.109;21230 B12096.79;28368 B12096.110;28842 B12096.81;31474 B12096.111;31593 B12096.83;29142 B12096.112;29859 B12096.85;33441 B12096.113;33741 B12096.87;37319 B12096.114;37442 B12096.140;39515 B12096.115;39698 B12096.91;32266 B12096.116;32467 B12096.93;33441 B12096.117;33741 B12096.95;38533 B12096.118;38662 B12096.97;39515 B12096.119;39698 B12096.99;40993 B12096.120;41072 B12096.101;41356 B12096.121;41413 B12096.103;41638 B12096.122;41743 B12096.105;41834 B12096.123;41874 B12096.107"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10058 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-159067) 33554432, degreeTerms% "10058 1;10060 -1;24257 -1;25025 -1;28368 -2;28842 -2;31474 -1;31593 -1;32766 -2;35106 -2;37319 -2;37442 -2;38533 -2;38662 -2;39515 -2;39698 -2;41175 -1;41470 -1;41638 -2;41743 -2;41834 -1;41874 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10060 B12096.139;24257 B12096.132;25025 B12096.80;28368 B12096.110;28842 B12096.81;28368 B12096.125;28842 B12096.82;31474 B12096.111;31593 B12096.83;32766 B12096.133;35106 B12096.88;37319 B12096.114;37442 B12096.140;38533 B12096.127;38662 B12096.90;39515 B12096.115;39698 B12096.91;32766 B12096.134;35106 B12096.96;38533 B12096.118;38662 B12096.97;37319 B12096.129;37442 B12096.98;39515 B12096.119;39698 B12096.99;41175 B12096.135;41470 B12096.104;41638 B12096.122;41743 B12096.105;41638 B12096.131;41743 B12096.106;41834 B12096.123;41874 B12096.107"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10058 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (225281) 67108864, degreeTerms% "10058 1;10059 -1;26571 -1;27692 -1;29142 -1;29859 -1;32266 -1;32467 -1;33441 -1;33741 -1;32766 -1;35106 -1;37319 -1;37442 -1;38533 -1;38662 -1;39515 -1;39698 -1;38827 -1;40901 -1;40993 -2;41072 -2;41356 -1;41413 -1;41175 -1;41470 -1;41638 -2;41743 -2;41834 -1;41874 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10059 B12096.139;26571 B12096.136;27692 B12096.84;29142 B12096.112;29859 B12096.85;32266 B12096.126;32467 B12096.86;33441 B12096.113;33741 B12096.87;32766 B12096.133;35106 B12096.88;37319 B12096.114;37442 B12096.140;38533 B12096.127;38662 B12096.90;39515 B12096.115;39698 B12096.91;38827 B12096.137;40901 B12096.100;40993 B12096.120;41072 B12096.101;40993 B12096.130;41072 B12096.102;41356 B12096.121;41413 B12096.103;41175 B12096.135;41470 B12096.104;41638 B12096.122;41743 B12096.105;41638 B12096.131;41743 B12096.106;41834 B12096.123;41874 B12096.107"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10058 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (225281) 67108864, degreeTerms% "10058 1;10059 -1;26571 -1;27692 -1;32266 -1;32467 -1;29142 -1;29859 -1;33441 -1;33741 -1;32766 -1;35106 -1;38533 -1;38662 -1;37319 -1;37442 -1;39515 -1;39698 -1;38827 -1;40901 -1;40993 -2;41072 -2;41356 -1;41413 -1;41175 -1;41470 -1;41638 -2;41743 -2;41834 -1;41874 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10059 B12096.139;26571 B12096.136;27692 B12096.84;29142 B12096.112;29859 B12096.85;32266 B12096.126;32467 B12096.86;33441 B12096.113;33741 B12096.87;32766 B12096.133;35106 B12096.88;37319 B12096.114;37442 B12096.140;38533 B12096.127;38662 B12096.90;39515 B12096.115;39698 B12096.91;38827 B12096.137;40901 B12096.100;40993 B12096.120;41072 B12096.101;40993 B12096.130;41072 B12096.102;41356 B12096.121;41413 B12096.103;41175 B12096.135;41470 B12096.104;41638 B12096.122;41743 B12096.105;41638 B12096.131;41743 B12096.106;41834 B12096.123;41874 B12096.107"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10063 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-141341) 16777216, degreeTerms% "10063 1;10069 -1;18345 -1;20316 -1;20324 -1;21231 -1;25018 -1;28843 -1;28854 -1;31594 -1;27693 -1;29860 -1;32469 -1;33744 -1;35089 -1;37441 -1;38663 -1;39699 -1;27702 -1;32478 -1;29869 -1;33756 -1;35091 -1;38673 -1;37452 -1;39724 -1;40903 -1;41074 -1;41084 -1;41414 -1;41464 -1;41744 -1;41756 -1;41875 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10069 B12096.75;18345 B12096.76;20316 B12096.77;20324 B12096.78;21231 B12096.79;25018 B12096.80;28843 B12096.81;28854 B12096.82;31594 B12096.83;27693 B12096.84;29860 B12096.141;32469 B12096.86;33744 B12096.87;35089 B12096.88;37441 B12096.89;38663 B12096.90;39699 B12096.91;27702 B12096.92;32478 B12096.93;29869 B12096.94;33756 B12096.95;35091 B12096.96;38673 B12096.97;37452 B12096.142;39724 B12096.99;40903 B12096.143;41074 B12096.101;41084 B12096.144;41414 B12096.103;41464 B12096.145;41744 B12096.105;41756 B12096.106;41875 B12096.107"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10063 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-857777) 67108864, degreeTerms% "10063 1;10068 -1;19555 -1;20316 -1;21133 -1;21231 -1;28369 -1;28843 -1;31475 -1;31594 -1;29143 -1;29860 -1;33443 -1;33744 -1;37317 -1;37441 -1;39516 -1;39699 -1;32278 -1;32478 -1;33454 -1;33756 -1;38545 -1;38673 -1;39528 -1;39724 -1;40995 -1;41074 -1;41357 -1;41414 -1;41639 -1;41744 -1;41835 -1;41875 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10068 B12096.75;19555 B12096.108;20316 B12096.77;21133 B12096.109;21231 B12096.79;28369 B12096.110;28843 B12096.81;31475 B12096.111;31594 B12096.83;29143 B12096.112;29860 B12096.141;33443 B12096.113;33744 B12096.87;37317 B12096.114;37441 B12096.89;39516 B12096.115;39699 B12096.91;32278 B12096.116;32478 B12096.93;33454 B12096.117;33756 B12096.95;38545 B12096.118;38673 B12096.97;39528 B12096.119;39724 B12096.99;40995 B12096.120;41074 B12096.101;41357 B12096.121;41414 B12096.103;41639 B12096.122;41744 B12096.105;41835 B12096.123;41875 B12096.107"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10063 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3303) 524288, degreeTerms% "10063 1;10067 -1;19585 -1;20324 -1;21133 -1;21231 -1;28379 -1;28854 -1;31475 -1;31594 -1;32268 -1;32469 -1;33443 -1;33744 -1;38534 -1;38663 -1;39516 -1;39699 -1;29183 -1;29869 -1;33454 -1;33756 -1;37330 -1;37452 -1;39528 -1;39724 -1;41006 -1;41084 -1;41357 -1;41414 -1;41651 -1;41756 -1;41835 -1;41875 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10067 B12096.75;19585 B12096.124;20324 B12096.78;21133 B12096.109;21231 B12096.79;28379 B12096.125;28854 B12096.82;31475 B12096.111;31594 B12096.83;32268 B12096.126;32469 B12096.86;33443 B12096.113;33744 B12096.87;38534 B12096.127;38663 B12096.90;39516 B12096.115;39699 B12096.91;29183 B12096.128;29869 B12096.94;33454 B12096.117;33756 B12096.95;37330 B12096.129;37452 B12096.142;39528 B12096.119;39724 B12096.99;41006 B12096.130;41084 B12096.144;41357 B12096.121;41414 B12096.103;41651 B12096.131;41756 B12096.106;41835 B12096.123;41875 B12096.107"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10063 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-939753) 67108864, degreeTerms% "10063 1;10066 -1;24240 -1;25018 -1;28369 -1;28843 -1;28379 -1;28854 -1;31475 -1;31594 -1;32715 -1;35089 -1;37317 -1;37441 -1;38534 -1;38663 -1;39516 -1;39699 -1;32717 -1;35091 -1;38545 -1;38673 -1;37330 -1;37452 -1;39528 -1;39724 -1;41147 -1;41464 -1;41639 -1;41744 -1;41651 -1;41756 -1;41835 -1;41875 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10066 B12096.75;24240 B12096.132;25018 B12096.80;28369 B12096.110;28843 B12096.81;28379 B12096.125;28854 B12096.82;31475 B12096.111;31594 B12096.83;32715 B12096.133;35089 B12096.88;37317 B12096.114;37441 B12096.89;38534 B12096.127;38663 B12096.90;39516 B12096.115;39699 B12096.91;32717 B12096.134;35091 B12096.96;38545 B12096.118;38673 B12096.97;37330 B12096.129;37452 B12096.142;39528 B12096.119;39724 B12096.99;41147 B12096.135;41464 B12096.145;41639 B12096.122;41744 B12096.105;41651 B12096.131;41756 B12096.106;41835 B12096.123;41875 B12096.107"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10063 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-974571) 67108864, degreeTerms% "10063 1;10065 -1;26570 -1;27693 -1;29143 -1;29860 -1;32268 -1;32469 -1;33443 -1;33744 -1;32715 -1;35089 -1;37317 -1;37441 -1;38534 -1;38663 -1;39516 -1;39699 -1;38824 -1;40903 -1;40995 -1;41074 -1;41006 -1;41084 -1;41357 -1;41414 -1;41147 -1;41464 -1;41639 -1;41744 -1;41651 -1;41756 -1;41835 -1;41875 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10065 B12096.75;26570 B12096.136;27693 B12096.84;29143 B12096.112;29860 B12096.141;32268 B12096.126;32469 B12096.86;33443 B12096.113;33744 B12096.87;32715 B12096.133;35089 B12096.88;37317 B12096.114;37441 B12096.89;38534 B12096.127;38663 B12096.90;39516 B12096.115;39699 B12096.91;38824 B12096.137;40903 B12096.143;40995 B12096.120;41074 B12096.101;41006 B12096.130;41084 B12096.144;41357 B12096.121;41414 B12096.103;41147 B12096.135;41464 B12096.145;41639 B12096.122;41744 B12096.105;41651 B12096.131;41756 B12096.106;41835 B12096.123;41875 B12096.107"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10063 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-162283) 16777216, degreeTerms% "10063 1;10064 -1;26577 -1;27702 -1;32278 -1;32478 -1;29183 -1;29869 -1;33454 -1;33756 -1;32717 -1;35091 -1;38545 -1;38673 -1;37330 -1;37452 -1;39528 -1;39724 -1;38824 -1;40903 -1;40995 -1;41074 -1;41006 -1;41084 -1;41357 -1;41414 -1;41147 -1;41464 -1;41639 -1;41744 -1;41651 -1;41756 -1;41835 -1;41875 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10064 B12096.75;26577 B12096.138;27702 B12096.92;32278 B12096.116;32478 B12096.93;29183 B12096.128;29869 B12096.94;33454 B12096.117;33756 B12096.95;32717 B12096.134;35091 B12096.96;38545 B12096.118;38673 B12096.97;37330 B12096.129;37452 B12096.142;39528 B12096.119;39724 B12096.99;38824 B12096.137;40903 B12096.143;40995 B12096.120;41074 B12096.101;41006 B12096.130;41084 B12096.144;41357 B12096.121;41414 B12096.103;41147 B12096.135;41464 B12096.145;41639 B12096.122;41744 B12096.105;41651 B12096.131;41756 B12096.106;41835 B12096.123;41875 B12096.107"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10070 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1145255) 67108864, degreeTerms% "10070 1;10076 -1;18346 -1;20317 -1;20326 -1;21232 -1;25026 -1;28845 -1;28857 -1;31595 -1;27691 -1;29859 -1;32468 -1;33743 -1;35097 -1;37442 -1;38664 -1;39700 -1;27704 -1;32479 -1;29870 -1;33757 -1;35112 -1;38675 -1;37463 -1;39726 -1;40902 -1;41073 -1;41085 -1;41415 -1;41471 -1;41745 -1;41758 -1;41876 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10076 B12096.75;18346 B12096.76;20317 B12096.77;20326 B12096.78;21232 B12096.79;25026 B12096.80;28845 B12096.81;28857 B12096.82;31595 B12096.83;27691 B12096.84;29859 B12096.141;32468 B12096.86;33743 B12096.87;35097 B12096.88;37442 B12096.89;38664 B12096.90;39700 B12096.91;27704 B12096.92;32479 B12096.93;29870 B12096.94;33757 B12096.95;35112 B12096.96;38675 B12096.97;37463 B12096.98;39726 B12096.99;40902 B12096.146;41073 B12096.101;41085 B12096.102;41415 B12096.103;41471 B12096.145;41745 B12096.105;41758 B12096.106;41876 B12096.107"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10070 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-689375) 67108864, degreeTerms% "10070 1;10075 -1;19556 -1;20317 -1;21134 -1;21232 -1;28370 -1;28845 -1;31476 -1;31595 -1;29141 -1;29859 -1;33442 -1;33743 -1;37318 -1;37442 -1;39517 -1;39700 -1;32279 -1;32479 -1;33455 -1;33757 -1;38547 -1;38675 -1;39530 -1;39726 -1;40994 -1;41073 -1;41358 -1;41415 -1;41640 -1;41745 -1;41836 -1;41876 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10075 B12096.75;19556 B12096.108;20317 B12096.77;21134 B12096.109;21232 B12096.79;28370 B12096.110;28845 B12096.81;31476 B12096.111;31595 B12096.83;29141 B12096.112;29859 B12096.141;33442 B12096.113;33743 B12096.87;37318 B12096.114;37442 B12096.89;39517 B12096.115;39700 B12096.91;32279 B12096.116;32479 B12096.93;33455 B12096.117;33757 B12096.95;38547 B12096.118;38675 B12096.97;39530 B12096.119;39726 B12096.99;40994 B12096.120;41073 B12096.101;41358 B12096.121;41415 B12096.103;41640 B12096.122;41745 B12096.105;41836 B12096.123;41876 B12096.107"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10070 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-825817) 33554432, degreeTerms% "10070 1;10074 -1;19587 -1;20326 -1;21134 -1;21232 -1;28381 -1;28857 -1;31476 -1;31595 -1;32267 -1;32468 -1;33442 -1;33743 -1;38535 -1;38664 -1;39517 -1;39700 -1;29184 -1;29870 -1;33455 -1;33757 -1;37350 -1;37463 -1;39530 -1;39726 -1;41007 -1;41085 -1;41358 -1;41415 -1;41653 -1;41758 -1;41836 -1;41876 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10074 B12096.75;19587 B12096.124;20326 B12096.78;21134 B12096.109;21232 B12096.79;28381 B12096.125;28857 B12096.82;31476 B12096.111;31595 B12096.83;32267 B12096.126;32468 B12096.86;33442 B12096.113;33743 B12096.87;38535 B12096.127;38664 B12096.90;39517 B12096.115;39700 B12096.91;29184 B12096.128;29870 B12096.94;33455 B12096.117;33757 B12096.95;37350 B12096.129;37463 B12096.98;39530 B12096.119;39726 B12096.99;41007 B12096.130;41085 B12096.102;41358 B12096.121;41415 B12096.103;41653 B12096.131;41758 B12096.106;41836 B12096.123;41876 B12096.107"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12160
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12176

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10070 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-151763) 8388608, degreeTerms% "10070 1;10073 -1;24258 -1;25026 -1;28370 -1;28845 -1;28381 -1;28857 -1;31476 -1;31595 -1;32749 -1;35097 -1;37318 -1;37442 -1;38535 -1;38664 -1;39517 -1;39700 -1;32769 -1;35112 -1;38547 -1;38675 -1;37350 -1;37463 -1;39530 -1;39726 -1;41168 -1;41471 -1;41640 -1;41745 -1;41653 -1;41758 -1;41836 -1;41876 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10073 B12096.75;24258 B12096.132;25026 B12096.80;28370 B12096.110;28845 B12096.81;28381 B12096.125;28857 B12096.82;31476 B12096.111;31595 B12096.83;32749 B12096.133;35097 B12096.88;37318 B12096.114;37442 B12096.89;38535 B12096.127;38664 B12096.90;39517 B12096.115;39700 B12096.91;32769 B12096.134;35112 B12096.96;38547 B12096.118;38675 B12096.97;37350 B12096.129;37463 B12096.98;39530 B12096.119;39726 B12096.99;41168 B12096.135;41471 B12096.145;41640 B12096.122;41745 B12096.105;41653 B12096.131;41758 B12096.106;41836 B12096.123;41876 B12096.107"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10070 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1329757) 67108864, degreeTerms% "10070 1;10072 -1;26545 -1;27691 -1;29141 -1;29859 -1;32267 -1;32468 -1;33442 -1;33743 -1;32749 -1;35097 -1;37318 -1;37442 -1;38535 -1;38664 -1;39517 -1;39700 -1;38803 -1;40902 -1;40994 -1;41073 -1;41007 -1;41085 -1;41358 -1;41415 -1;41168 -1;41471 -1;41640 -1;41745 -1;41653 -1;41758 -1;41836 -1;41876 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10072 B12096.75;26545 B12096.136;27691 B12096.84;29141 B12096.112;29859 B12096.141;32267 B12096.126;32468 B12096.86;33442 B12096.113;33743 B12096.87;32749 B12096.133;35097 B12096.88;37318 B12096.114;37442 B12096.89;38535 B12096.127;38664 B12096.90;39517 B12096.115;39700 B12096.91;38803 B12096.137;40902 B12096.146;40994 B12096.120;41073 B12096.101;41007 B12096.130;41085 B12096.102;41358 B12096.121;41415 B12096.103;41168 B12096.135;41471 B12096.145;41640 B12096.122;41745 B12096.105;41653 B12096.131;41758 B12096.106;41836 B12096.123;41876 B12096.107"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10070 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1324803) 67108864, degreeTerms% "10070 1;10071 -1;26583 -1;27704 -1;32279 -1;32479 -1;29184 -1;29870 -1;33455 -1;33757 -1;32769 -1;35112 -1;38547 -1;38675 -1;37350 -1;37463 -1;39530 -1;39726 -1;38803 -1;40902 -1;40994 -1;41073 -1;41007 -1;41085 -1;41358 -1;41415 -1;41168 -1;41471 -1;41640 -1;41745 -1;41653 -1;41758 -1;41836 -1;41876 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10071 B12096.75;26583 B12096.138;27704 B12096.92;32279 B12096.116;32479 B12096.93;29184 B12096.128;29870 B12096.94;33455 B12096.117;33757 B12096.95;32769 B12096.134;35112 B12096.96;38547 B12096.118;38675 B12096.97;37350 B12096.129;37463 B12096.98;39530 B12096.119;39726 B12096.99;38803 B12096.137;40902 B12096.146;40994 B12096.120;41073 B12096.101;41007 B12096.130;41085 B12096.102;41358 B12096.121;41415 B12096.103;41168 B12096.135;41471 B12096.145;41640 B12096.122;41745 B12096.105;41653 B12096.131;41758 B12096.106;41836 B12096.123;41876 B12096.107"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10077 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1068785) 67108864, degreeTerms% "10077 1;10083 -1;18347 -1;20318 -1;20325 -1;21233 -1;25027 -1;28846 -1;28856 -1;31596 -1;27695 -1;29861 -1;32470 -1;33745 -1;35105 -1;37443 -1;38665 -1;39701 -1;27693 -1;32477 -1;29867 -1;33755 -1;35099 -1;38674 -1;37462 -1;39725 -1;40903 -1;41075 -1;41084 -1;41416 -1;41472 -1;41746 -1;41757 -1;41877 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10083 B12096.75;18347 B12096.76;20318 B12096.77;20325 B12096.78;21233 B12096.79;25027 B12096.80;28846 B12096.81;28856 B12096.82;31596 B12096.83;27695 B12096.84;29861 B12096.85;32470 B12096.86;33745 B12096.87;35105 B12096.88;37443 B12096.89;38665 B12096.90;39701 B12096.91;27693 B12096.147;32477 B12096.93;29867 B12096.94;33755 B12096.95;35099 B12096.96;38674 B12096.97;37462 B12096.142;39725 B12096.99;40903 B12096.148;41075 B12096.101;41084 B12096.102;41416 B12096.103;41472 B12096.149;41746 B12096.105;41757 B12096.106;41877 B12096.107"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10077 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-789559) 33554432, degreeTerms% "10077 1;10082 -1;19557 -1;20318 -1;21135 -1;21233 -1;28371 -1;28846 -1;31477 -1;31596 -1;29144 -1;29861 -1;33444 -1;33745 -1;37320 -1;37443 -1;39518 -1;39701 -1;32277 -1;32477 -1;33453 -1;33755 -1;38546 -1;38674 -1;39529 -1;39725 -1;40996 -1;41075 -1;41359 -1;41416 -1;41641 -1;41746 -1;41837 -1;41877 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10082 B12096.75;19557 B12096.108;20318 B12096.77;21135 B12096.109;21233 B12096.79;28371 B12096.110;28846 B12096.81;31477 B12096.111;31596 B12096.83;29144 B12096.112;29861 B12096.85;33444 B12096.113;33745 B12096.87;37320 B12096.114;37443 B12096.89;39518 B12096.115;39701 B12096.91;32277 B12096.116;32477 B12096.93;33453 B12096.117;33755 B12096.95;38546 B12096.118;38674 B12096.97;39529 B12096.119;39725 B12096.99;40996 B12096.120;41075 B12096.101;41359 B12096.121;41416 B12096.103;41641 B12096.122;41746 B12096.105;41837 B12096.123;41877 B12096.107"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10077 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1251787) 67108864, degreeTerms% "10077 1;10081 -1;19586 -1;20325 -1;21135 -1;21233 -1;28380 -1;28856 -1;31477 -1;31596 -1;32269 -1;32470 -1;33444 -1;33745 -1;38536 -1;38665 -1;39518 -1;39701 -1;29176 -1;29867 -1;33453 -1;33755 -1;37340 -1;37462 -1;39529 -1;39725 -1;41005 -1;41084 -1;41359 -1;41416 -1;41652 -1;41757 -1;41837 -1;41877 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10081 B12096.75;19586 B12096.124;20325 B12096.78;21135 B12096.109;21233 B12096.79;28380 B12096.125;28856 B12096.82;31477 B12096.111;31596 B12096.83;32269 B12096.126;32470 B12096.86;33444 B12096.113;33745 B12096.87;38536 B12096.127;38665 B12096.90;39518 B12096.115;39701 B12096.91;29176 B12096.128;29867 B12096.94;33453 B12096.117;33755 B12096.95;37340 B12096.129;37462 B12096.142;39529 B12096.119;39725 B12096.99;41005 B12096.130;41084 B12096.102;41359 B12096.121;41416 B12096.103;41652 B12096.131;41757 B12096.106;41837 B12096.123;41877 B12096.107"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10077 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1367717) 67108864, degreeTerms% "10077 1;10080 -1;24259 -1;25027 -1;28371 -1;28846 -1;28380 -1;28856 -1;31477 -1;31596 -1;32765 -1;35105 -1;37320 -1;37443 -1;38536 -1;38665 -1;39518 -1;39701 -1;32751 -1;35099 -1;38546 -1;38674 -1;37340 -1;37462 -1;39529 -1;39725 -1;41169 -1;41472 -1;41641 -1;41746 -1;41652 -1;41757 -1;41837 -1;41877 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10080 B12096.75;24259 B12096.132;25027 B12096.80;28371 B12096.110;28846 B12096.81;28380 B12096.125;28856 B12096.82;31477 B12096.111;31596 B12096.83;32765 B12096.133;35105 B12096.88;37320 B12096.114;37443 B12096.89;38536 B12096.127;38665 B12096.90;39518 B12096.115;39701 B12096.91;32751 B12096.134;35099 B12096.96;38546 B12096.118;38674 B12096.97;37340 B12096.129;37462 B12096.142;39529 B12096.119;39725 B12096.99;41169 B12096.150;41472 B12096.149;41641 B12096.122;41746 B12096.105;41652 B12096.131;41757 B12096.106;41837 B12096.123;41877 B12096.107"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10077 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-155883) 8388608, degreeTerms% "10077 1;10079 -1;26572 -1;27695 -1;29144 -1;29861 -1;32269 -1;32470 -1;33444 -1;33745 -1;32765 -1;35105 -1;37320 -1;37443 -1;38536 -1;38665 -1;39518 -1;39701 -1;38804 -1;40903 -1;40996 -1;41075 -1;41005 -1;41084 -1;41359 -1;41416 -1;41169 -1;41472 -1;41641 -1;41746 -1;41652 -1;41757 -1;41837 -1;41877 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10079 B12096.75;26572 B12096.136;27695 B12096.84;29144 B12096.112;29861 B12096.85;32269 B12096.126;32470 B12096.86;33444 B12096.113;33745 B12096.87;32765 B12096.133;35105 B12096.88;37320 B12096.114;37443 B12096.89;38536 B12096.127;38665 B12096.90;39518 B12096.115;39701 B12096.91;38804 B12096.151;40903 B12096.148;40996 B12096.120;41075 B12096.101;41005 B12096.130;41084 B12096.102;41359 B12096.121;41416 B12096.103;41169 B12096.150;41472 B12096.149;41641 B12096.122;41746 B12096.105;41652 B12096.131;41757 B12096.106;41837 B12096.123;41877 B12096.107"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10077 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1346593) 67108864, degreeTerms% "10077 1;10078 -1;26547 -1;27693 -1;32277 -1;32477 -1;29176 -1;29867 -1;33453 -1;33755 -1;32751 -1;35099 -1;38546 -1;38674 -1;37340 -1;37462 -1;39529 -1;39725 -1;38804 -1;40903 -1;40996 -1;41075 -1;41005 -1;41084 -1;41359 -1;41416 -1;41169 -1;41472 -1;41641 -1;41746 -1;41652 -1;41757 -1;41837 -1;41877 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10078 B12096.75;26547 B12096.138;27693 B12096.147;32277 B12096.116;32477 B12096.93;29176 B12096.128;29867 B12096.94;33453 B12096.117;33755 B12096.95;32751 B12096.134;35099 B12096.96;38546 B12096.118;38674 B12096.97;37340 B12096.129;37462 B12096.142;39529 B12096.119;39725 B12096.99;38804 B12096.151;40903 B12096.148;40996 B12096.120;41075 B12096.101;41005 B12096.130;41084 B12096.102;41359 B12096.121;41416 B12096.103;41169 B12096.150;41472 B12096.149;41641 B12096.122;41746 B12096.105;41652 B12096.131;41757 B12096.106;41837 B12096.123;41877 B12096.107"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10084 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1049635) 67108864, degreeTerms% "10084 1;10090 -1;18349 -1;20319 -1;20329 -1;21234 -1;25029 -1;28847 -1;28861 -1;31597 -1;27696 -1;29862 -1;32471 -1;33747 -1;35107 -1;37444 -1;38666 -1;39703 -1;27709 -1;32483 -1;29875 -1;33763 -1;35120 -1;38679 -1;37469 -1;39733 -1;40904 -1;41077 -1;41089 -1;41421 -1;41476 -1;41751 -1;41765 -1;41883 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10090 B12096.75;18349 B12096.76;20319 B12096.77;20329 B12096.78;21234 B12096.79;25029 B12096.80;28847 B12096.81;28861 B12096.82;31597 B12096.83;27696 B12096.84;29862 B12096.141;32471 B12096.86;33747 B12096.87;35107 B12096.88;37444 B12096.89;38666 B12096.90;39703 B12096.91;27709 B12096.92;32483 B12096.93;29875 B12096.94;33763 B12096.95;35120 B12096.96;38679 B12096.97;37469 B12096.98;39733 B12096.99;40904 B12096.152;41077 B12096.101;41089 B12096.144;41421 B12096.103;41476 B12096.104;41751 B12096.105;41765 B12096.106;41883 B12096.107"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10084 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-654883) 33554432, degreeTerms% "10084 1;10089 -1;19551 -1;20319 -1;21136 -1;21234 -1;28372 -1;28847 -1;31478 -1;31597 -1;29138 -1;29862 -1;33446 -1;33747 -1;37321 -1;37444 -1;39520 -1;39703 -1;32284 -1;32483 -1;33461 -1;33763 -1;38551 -1;38679 -1;39537 -1;39733 -1;40998 -1;41077 -1;41364 -1;41421 -1;41646 -1;41751 -1;41843 -1;41883 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10089 B12096.75;19551 B12096.108;20319 B12096.77;21136 B12096.109;21234 B12096.79;28372 B12096.110;28847 B12096.81;31478 B12096.111;31597 B12096.83;29138 B12096.112;29862 B12096.141;33446 B12096.113;33747 B12096.87;37321 B12096.114;37444 B12096.89;39520 B12096.115;39703 B12096.91;32284 B12096.116;32483 B12096.93;33461 B12096.117;33763 B12096.95;38551 B12096.118;38679 B12096.97;39537 B12096.119;39733 B12096.99;40998 B12096.120;41077 B12096.101;41364 B12096.121;41421 B12096.103;41646 B12096.122;41751 B12096.105;41843 B12096.123;41883 B12096.107"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10084 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1583551) 67108864, degreeTerms% "10084 1;10088 -1;19588 -1;20329 -1;21136 -1;21234 -1;28385 -1;28861 -1;31478 -1;31597 -1;32270 -1;32471 -1;33446 -1;33747 -1;38537 -1;38666 -1;39520 -1;39703 -1;29187 -1;29875 -1;33461 -1;33763 -1;37355 -1;37469 -1;39537 -1;39733 -1;41014 -1;41089 -1;41364 -1;41421 -1;41660 -1;41765 -1;41843 -1;41883 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10088 B12096.75;19588 B12096.124;20329 B12096.78;21136 B12096.109;21234 B12096.79;28385 B12096.125;28861 B12096.82;31478 B12096.111;31597 B12096.83;32270 B12096.126;32471 B12096.86;33446 B12096.113;33747 B12096.87;38537 B12096.127;38666 B12096.90;39520 B12096.115;39703 B12096.91;29187 B12096.128;29875 B12096.94;33461 B12096.117;33763 B12096.95;37355 B12096.129;37469 B12096.98;39537 B12096.119;39733 B12096.99;41014 B12096.130;41089 B12096.144;41364 B12096.121;41421 B12096.103;41660 B12096.131;41765 B12096.106;41843 B12096.123;41883 B12096.107"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10084 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-683881) 33554432, degreeTerms% "10084 1;10087 -1;24246 -1;25029 -1;28372 -1;28847 -1;28385 -1;28861 -1;31478 -1;31597 -1;32725 -1;35107 -1;37321 -1;37444 -1;38537 -1;38666 -1;39520 -1;39703 -1;32736 -1;35120 -1;38551 -1;38679 -1;37355 -1;37469 -1;39537 -1;39733 -1;41160 -1;41476 -1;41646 -1;41751 -1;41660 -1;41765 -1;41843 -1;41883 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10087 B12096.75;24246 B12096.132;25029 B12096.80;28372 B12096.110;28847 B12096.81;28385 B12096.125;28861 B12096.82;31478 B12096.111;31597 B12096.83;32725 B12096.133;35107 B12096.88;37321 B12096.114;37444 B12096.89;38537 B12096.127;38666 B12096.90;39520 B12096.115;39703 B12096.91;32736 B12096.134;35120 B12096.96;38551 B12096.118;38679 B12096.97;37355 B12096.129;37469 B12096.98;39537 B12096.119;39733 B12096.99;41160 B12096.135;41476 B12096.104;41646 B12096.122;41751 B12096.105;41660 B12096.131;41765 B12096.106;41843 B12096.123;41883 B12096.107"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10084 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-518293) 67108864, degreeTerms% "10084 1;10086 -1;26573 -1;27696 -1;29138 -1;29862 -1;32270 -1;32471 -1;33446 -1;33747 -1;32725 -1;35107 -1;37321 -1;37444 -1;38537 -1;38666 -1;39520 -1;39703 -1;38828 -1;40904 -1;40998 -1;41077 -1;41014 -1;41089 -1;41364 -1;41421 -1;41160 -1;41476 -1;41646 -1;41751 -1;41660 -1;41765 -1;41843 -1;41883 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10086 B12096.75;26573 B12096.136;27696 B12096.84;29138 B12096.112;29862 B12096.141;32270 B12096.126;32471 B12096.86;33446 B12096.113;33747 B12096.87;32725 B12096.133;35107 B12096.88;37321 B12096.114;37444 B12096.89;38537 B12096.127;38666 B12096.90;39520 B12096.115;39703 B12096.91;38828 B12096.137;40904 B12096.152;40998 B12096.120;41077 B12096.101;41014 B12096.130;41089 B12096.144;41364 B12096.121;41421 B12096.103;41160 B12096.135;41476 B12096.104;41646 B12096.122;41751 B12096.105;41660 B12096.131;41765 B12096.106;41843 B12096.123;41883 B12096.107"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10084 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-928165) 67108864, degreeTerms% "10084 1;10085 -1;26586 -1;27709 -1;32284 -1;32483 -1;29187 -1;29875 -1;33461 -1;33763 -1;32736 -1;35120 -1;38551 -1;38679 -1;37355 -1;37469 -1;39537 -1;39733 -1;38828 -1;40904 -1;40998 -1;41077 -1;41014 -1;41089 -1;41364 -1;41421 -1;41160 -1;41476 -1;41646 -1;41751 -1;41660 -1;41765 -1;41843 -1;41883 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10085 B12096.75;26586 B12096.138;27709 B12096.92;32284 B12096.116;32483 B12096.93;29187 B12096.128;29875 B12096.94;33461 B12096.117;33763 B12096.95;32736 B12096.134;35120 B12096.96;38551 B12096.118;38679 B12096.97;37355 B12096.129;37469 B12096.98;39537 B12096.119;39733 B12096.99;38828 B12096.137;40904 B12096.152;40998 B12096.120;41077 B12096.101;41014 B12096.130;41089 B12096.144;41364 B12096.121;41421 B12096.103;41160 B12096.135;41476 B12096.104;41646 B12096.122;41751 B12096.105;41660 B12096.131;41765 B12096.106;41843 B12096.123;41883 B12096.107"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10091 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-346391) 67108864, degreeTerms% "10091 1;10097 -1;18350 -1;20320 -1;20330 -1;21235 -1;25032 -1;28849 -1;28862 -1;31598 -1;27697 -1;29863 -1;32472 -1;33748 -1;35110 -1;37445 -1;38667 -1;39704 -1;27707 -1;32482 -1;29874 -1;33762 -1;35122 -1;38680 -1;37470 -1;39734 -1;40904 -1;41078 -1;41089 -1;41422 -1;41477 -1;41752 -1;41766 -1;41884 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10097 B12096.75;18350 B12096.76;20320 B12096.77;20330 B12096.78;21235 B12096.79;25032 B12096.80;28849 B12096.81;28862 B12096.82;31598 B12096.83;27697 B12096.84;29863 B12096.85;32472 B12096.86;33748 B12096.87;35110 B12096.88;37445 B12096.89;38667 B12096.90;39704 B12096.91;27707 B12096.92;32482 B12096.93;29874 B12096.94;33762 B12096.95;35122 B12096.96;38680 B12096.97;37470 B12096.98;39734 B12096.99;40904 B12096.100;41078 B12096.101;41089 B12096.102;41422 B12096.103;41477 B12096.104;41752 B12096.105;41766 B12096.106;41884 B12096.107"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12176
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12192

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10091 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-271709) 33554432, degreeTerms% "10091 1;10096 -1;19552 -1;20320 -1;21138 -1;21235 -1;28374 -1;28849 -1;31480 -1;31598 -1;29140 -1;29863 -1;33447 -1;33748 -1;37323 -1;37445 -1;39521 -1;39704 -1;32282 -1;32482 -1;33460 -1;33762 -1;38552 -1;38680 -1;39538 -1;39734 -1;40999 -1;41078 -1;41365 -1;41422 -1;41647 -1;41752 -1;41844 -1;41884 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10096 B12096.75;19552 B12096.108;20320 B12096.77;21138 B12096.109;21235 B12096.79;28374 B12096.110;28849 B12096.81;31480 B12096.111;31598 B12096.83;29140 B12096.112;29863 B12096.85;33447 B12096.113;33748 B12096.87;37323 B12096.114;37445 B12096.89;39521 B12096.115;39704 B12096.91;32282 B12096.116;32482 B12096.93;33460 B12096.117;33762 B12096.95;38552 B12096.118;38680 B12096.97;39538 B12096.119;39734 B12096.99;40999 B12096.120;41078 B12096.101;41365 B12096.121;41422 B12096.103;41647 B12096.122;41752 B12096.105;41844 B12096.123;41884 B12096.107"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10091 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-62885) 16777216, degreeTerms% "10091 1;10095 -1;19589 -1;20330 -1;21138 -1;21235 -1;28386 -1;28862 -1;31480 -1;31598 -1;32271 -1;32472 -1;33447 -1;33748 -1;38538 -1;38667 -1;39521 -1;39704 -1;29185 -1;29874 -1;33460 -1;33762 -1;37357 -1;37470 -1;39538 -1;39734 -1;41013 -1;41089 -1;41365 -1;41422 -1;41661 -1;41766 -1;41844 -1;41884 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10095 B12096.75;19589 B12096.124;20330 B12096.78;21138 B12096.109;21235 B12096.79;28386 B12096.125;28862 B12096.82;31480 B12096.111;31598 B12096.83;32271 B12096.126;32472 B12096.86;33447 B12096.113;33748 B12096.87;38538 B12096.127;38667 B12096.90;39521 B12096.115;39704 B12096.91;29185 B12096.128;29874 B12096.94;33460 B12096.117;33762 B12096.95;37357 B12096.129;37470 B12096.98;39538 B12096.119;39734 B12096.99;41013 B12096.130;41089 B12096.102;41365 B12096.121;41422 B12096.103;41661 B12096.131;41766 B12096.106;41844 B12096.123;41884 B12096.107"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10091 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-599869) 67108864, degreeTerms% "10091 1;10094 -1;24260 -1;25032 -1;28374 -1;28849 -1;28386 -1;28862 -1;31480 -1;31598 -1;32767 -1;35110 -1;37323 -1;37445 -1;38538 -1;38667 -1;39521 -1;39704 -1;32757 -1;35122 -1;38552 -1;38680 -1;37357 -1;37470 -1;39538 -1;39734 -1;41179 -1;41477 -1;41647 -1;41752 -1;41661 -1;41766 -1;41844 -1;41884 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10094 B12096.75;24260 B12096.132;25032 B12096.80;28374 B12096.110;28849 B12096.81;28386 B12096.125;28862 B12096.82;31480 B12096.111;31598 B12096.83;32767 B12096.133;35110 B12096.88;37323 B12096.114;37445 B12096.89;38538 B12096.127;38667 B12096.90;39521 B12096.115;39704 B12096.91;32757 B12096.134;35122 B12096.96;38552 B12096.118;38680 B12096.97;37357 B12096.129;37470 B12096.98;39538 B12096.119;39734 B12096.99;41179 B12096.135;41477 B12096.104;41647 B12096.122;41752 B12096.105;41661 B12096.131;41766 B12096.106;41844 B12096.123;41884 B12096.107"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10091 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-234713) 67108864, degreeTerms% "10091 1;10093 -1;26574 -1;27697 -1;29140 -1;29863 -1;32271 -1;32472 -1;33447 -1;33748 -1;32767 -1;35110 -1;37323 -1;37445 -1;38538 -1;38667 -1;39521 -1;39704 -1;38813 -1;40904 -1;40999 -1;41078 -1;41013 -1;41089 -1;41365 -1;41422 -1;41179 -1;41477 -1;41647 -1;41752 -1;41661 -1;41766 -1;41844 -1;41884 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10093 B12096.75;26574 B12096.136;27697 B12096.84;29140 B12096.112;29863 B12096.85;32271 B12096.126;32472 B12096.86;33447 B12096.113;33748 B12096.87;32767 B12096.133;35110 B12096.88;37323 B12096.114;37445 B12096.89;38538 B12096.127;38667 B12096.90;39521 B12096.115;39704 B12096.91;38813 B12096.151;40904 B12096.100;40999 B12096.120;41078 B12096.101;41013 B12096.130;41089 B12096.102;41365 B12096.121;41422 B12096.103;41179 B12096.135;41477 B12096.104;41647 B12096.122;41752 B12096.105;41661 B12096.131;41766 B12096.106;41844 B12096.123;41884 B12096.107"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10091 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-286745) 33554432, degreeTerms% "10091 1;10092 -1;26556 -1;27707 -1;32282 -1;32482 -1;29185 -1;29874 -1;33460 -1;33762 -1;32757 -1;35122 -1;38552 -1;38680 -1;37357 -1;37470 -1;39538 -1;39734 -1;38813 -1;40904 -1;40999 -1;41078 -1;41013 -1;41089 -1;41365 -1;41422 -1;41179 -1;41477 -1;41647 -1;41752 -1;41661 -1;41766 -1;41844 -1;41884 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10092 B12096.75;26556 B12096.138;27707 B12096.92;32282 B12096.116;32482 B12096.93;29185 B12096.128;29874 B12096.94;33460 B12096.117;33762 B12096.95;32757 B12096.134;35122 B12096.96;38552 B12096.118;38680 B12096.97;37357 B12096.129;37470 B12096.98;39538 B12096.119;39734 B12096.99;38813 B12096.151;40904 B12096.100;40999 B12096.120;41078 B12096.101;41013 B12096.130;41089 B12096.102;41365 B12096.121;41422 B12096.103;41179 B12096.135;41477 B12096.104;41647 B12096.122;41752 B12096.105;41661 B12096.131;41766 B12096.106;41844 B12096.123;41884 B12096.107"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10098 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-54193) 4194304, degreeTerms% "10098 1;10104 -1;18351 -1;20321 -1;20327 -1;21236 -1;25030 -1;28850 -1;28858 -1;31599 -1;27700 -1;29865 -1;32474 -1;33751 -1;35108 -1;37447 -1;38669 -1;39708 -1;27705 -1;32480 -1;29872 -1;33759 -1;35119 -1;38676 -1;37465 -1;39728 -1;40906 -1;41082 -1;41087 -1;41423 -1;41478 -1;41753 -1;41763 -1;41885 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10104 B12096.75;18351 B12096.76;20321 B12096.77;20327 B12096.78;21236 B12096.79;25030 B12096.80;28850 B12096.81;28858 B12096.82;31599 B12096.83;27700 B12096.84;29865 B12096.85;32474 B12096.86;33751 B12096.87;35108 B12096.88;37447 B12096.89;38669 B12096.90;39708 B12096.91;27705 B12096.92;32480 B12096.93;29872 B12096.94;33759 B12096.95;35119 B12096.96;38676 B12096.97;37465 B12096.98;39728 B12096.99;40906 B12096.100;41082 B12096.101;41087 B12096.102;41423 B12096.103;41478 B12096.104;41753 B12096.105;41763 B12096.106;41885 B12096.107"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10098 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (55799) 16777216, degreeTerms% "10098 1;10103 -1;19558 -1;20321 -1;21139 -1;21236 -1;28375 -1;28850 -1;31481 -1;31599 -1;29147 -1;29865 -1;33450 -1;33751 -1;37325 -1;37447 -1;39525 -1;39708 -1;32280 -1;32480 -1;33457 -1;33759 -1;38548 -1;38676 -1;39532 -1;39728 -1;41003 -1;41082 -1;41366 -1;41423 -1;41648 -1;41753 -1;41845 -1;41885 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10103 B12096.75;19558 B12096.108;20321 B12096.77;21139 B12096.109;21236 B12096.79;28375 B12096.110;28850 B12096.81;31481 B12096.111;31599 B12096.83;29147 B12096.112;29865 B12096.85;33450 B12096.113;33751 B12096.87;37325 B12096.114;37447 B12096.89;39525 B12096.115;39708 B12096.91;32280 B12096.116;32480 B12096.93;33457 B12096.117;33759 B12096.95;38548 B12096.118;38676 B12096.97;39532 B12096.119;39728 B12096.99;41003 B12096.120;41082 B12096.101;41366 B12096.121;41423 B12096.103;41648 B12096.122;41753 B12096.105;41845 B12096.123;41885 B12096.107"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10098 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1670287) 67108864, degreeTerms% "10098 1;10102 -1;19563 -1;20327 -1;21139 -1;21236 -1;28382 -1;28858 -1;31481 -1;31599 -1;32274 -1;32474 -1;33450 -1;33751 -1;38540 -1;38669 -1;39525 -1;39708 -1;29152 -1;29872 -1;33457 -1;33759 -1;37351 -1;37465 -1;39532 -1;39728 -1;41009 -1;41087 -1;41366 -1;41423 -1;41658 -1;41763 -1;41845 -1;41885 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10102 B12096.75;19563 B12096.124;20327 B12096.78;21139 B12096.109;21236 B12096.79;28382 B12096.125;28858 B12096.82;31481 B12096.111;31599 B12096.83;32274 B12096.126;32474 B12096.86;33450 B12096.113;33751 B12096.87;38540 B12096.127;38669 B12096.90;39525 B12096.115;39708 B12096.91;29152 B12096.128;29872 B12096.94;33457 B12096.117;33759 B12096.95;37351 B12096.129;37465 B12096.98;39532 B12096.119;39728 B12096.99;41009 B12096.130;41087 B12096.102;41366 B12096.121;41423 B12096.103;41658 B12096.131;41763 B12096.106;41845 B12096.123;41885 B12096.107"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10098 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-92791) 8388608, degreeTerms% "10098 1;10101 -1;24247 -1;25030 -1;28375 -1;28850 -1;28382 -1;28858 -1;31481 -1;31599 -1;32734 -1;35108 -1;37325 -1;37447 -1;38540 -1;38669 -1;39525 -1;39708 -1;32727 -1;35119 -1;38548 -1;38676 -1;37351 -1;37465 -1;39532 -1;39728 -1;41161 -1;41478 -1;41648 -1;41753 -1;41658 -1;41763 -1;41845 -1;41885 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10101 B12096.75;24247 B12096.153;25030 B12096.80;28375 B12096.110;28850 B12096.81;28382 B12096.125;28858 B12096.82;31481 B12096.111;31599 B12096.83;32734 B12096.133;35108 B12096.88;37325 B12096.114;37447 B12096.89;38540 B12096.127;38669 B12096.90;39525 B12096.115;39708 B12096.91;32727 B12096.134;35119 B12096.96;38548 B12096.118;38676 B12096.97;37351 B12096.129;37465 B12096.98;39532 B12096.119;39728 B12096.99;41161 B12096.150;41478 B12096.104;41648 B12096.122;41753 B12096.105;41658 B12096.131;41763 B12096.106;41845 B12096.123;41885 B12096.107"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10098 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-819593) 67108864, degreeTerms% "10098 1;10100 -1;26575 -1;27700 -1;29147 -1;29865 -1;32274 -1;32474 -1;33450 -1;33751 -1;32734 -1;35108 -1;37325 -1;37447 -1;38540 -1;38669 -1;39525 -1;39708 -1;38829 -1;40906 -1;41003 -1;41082 -1;41009 -1;41087 -1;41366 -1;41423 -1;41161 -1;41478 -1;41648 -1;41753 -1;41658 -1;41763 -1;41845 -1;41885 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10100 B12096.75;26575 B12096.136;27700 B12096.84;29147 B12096.112;29865 B12096.85;32274 B12096.126;32474 B12096.86;33450 B12096.113;33751 B12096.87;32734 B12096.133;35108 B12096.88;37325 B12096.114;37447 B12096.89;38540 B12096.127;38669 B12096.90;39525 B12096.115;39708 B12096.91;38829 B12096.137;40906 B12096.100;41003 B12096.120;41082 B12096.101;41009 B12096.130;41087 B12096.102;41366 B12096.121;41423 B12096.103;41161 B12096.150;41478 B12096.104;41648 B12096.122;41753 B12096.105;41658 B12096.131;41763 B12096.106;41845 B12096.123;41885 B12096.107"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10098 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-640743) 67108864, degreeTerms% "10098 1;10099 -1;26584 -1;27705 -1;32280 -1;32480 -1;29152 -1;29872 -1;33457 -1;33759 -1;32727 -1;35119 -1;38548 -1;38676 -1;37351 -1;37465 -1;39532 -1;39728 -1;38829 -1;40906 -1;41003 -1;41082 -1;41009 -1;41087 -1;41366 -1;41423 -1;41161 -1;41478 -1;41648 -1;41753 -1;41658 -1;41763 -1;41845 -1;41885 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10099 B12096.75;26584 B12096.138;27705 B12096.92;32280 B12096.116;32480 B12096.93;29152 B12096.128;29872 B12096.94;33457 B12096.117;33759 B12096.95;32727 B12096.134;35119 B12096.96;38548 B12096.118;38676 B12096.97;37351 B12096.129;37465 B12096.98;39532 B12096.119;39728 B12096.99;38829 B12096.137;40906 B12096.100;41003 B12096.120;41082 B12096.101;41009 B12096.130;41087 B12096.102;41366 B12096.121;41423 B12096.103;41161 B12096.150;41478 B12096.104;41648 B12096.122;41753 B12096.105;41658 B12096.131;41763 B12096.106;41845 B12096.123;41885 B12096.107"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10105 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-378317) 33554432, degreeTerms% "10105 1;10111 -1;18352 -1;20322 -1;20328 -1;21237 -1;25033 -1;28851 -1;28860 -1;31600 -1;27698 -1;29864 -1;32473 -1;33750 -1;35109 -1;37448 -1;38670 -1;39709 -1;27706 -1;32481 -1;29873 -1;33760 -1;35124 -1;38677 -1;37466 -1;39729 -1;40905 -1;41081 -1;41088 -1;41424 -1;41479 -1;41754 -1;41764 -1;41886 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10111 B12096.75;18352 B12096.76;20322 B12096.77;20328 B12096.78;21237 B12096.79;25033 B12096.80;28851 B12096.81;28860 B12096.82;31600 B12096.83;27698 B12096.84;29864 B12096.85;32473 B12096.86;33750 B12096.87;35109 B12096.88;37448 B12096.89;38670 B12096.90;39709 B12096.91;27706 B12096.92;32481 B12096.93;29873 B12096.94;33760 B12096.95;35124 B12096.96;38677 B12096.97;37466 B12096.98;39729 B12096.99;40905 B12096.100;41081 B12096.101;41088 B12096.102;41424 B12096.103;41479 B12096.104;41754 B12096.105;41764 B12096.106;41886 B12096.107"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10105 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-932335) 67108864, degreeTerms% "10105 1;10110 -1;19559 -1;20322 -1;21141 -1;21237 -1;28376 -1;28851 -1;31483 -1;31600 -1;29145 -1;29864 -1;33449 -1;33750 -1;37327 -1;37448 -1;39526 -1;39709 -1;32281 -1;32481 -1;33458 -1;33760 -1;38549 -1;38677 -1;39533 -1;39729 -1;41002 -1;41081 -1;41367 -1;41424 -1;41649 -1;41754 -1;41846 -1;41886 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10110 B12096.75;19559 B12096.108;20322 B12096.77;21141 B12096.109;21237 B12096.79;28376 B12096.110;28851 B12096.81;31483 B12096.111;31600 B12096.83;29145 B12096.112;29864 B12096.85;33449 B12096.113;33750 B12096.87;37327 B12096.114;37448 B12096.89;39526 B12096.115;39709 B12096.91;32281 B12096.116;32481 B12096.93;33458 B12096.117;33760 B12096.95;38549 B12096.118;38677 B12096.97;39533 B12096.119;39729 B12096.99;41002 B12096.120;41081 B12096.101;41367 B12096.121;41424 B12096.103;41649 B12096.122;41754 B12096.105;41846 B12096.123;41886 B12096.107"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10105 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-494967) 67108864, degreeTerms% "10105 1;10109 -1;19571 -1;20328 -1;21141 -1;21237 -1;28384 -1;28860 -1;31483 -1;31600 -1;32272 -1;32473 -1;33449 -1;33750 -1;38541 -1;38670 -1;39526 -1;39709 -1;29169 -1;29873 -1;33458 -1;33760 -1;37353 -1;37466 -1;39533 -1;39729 -1;41010 -1;41088 -1;41367 -1;41424 -1;41659 -1;41764 -1;41846 -1;41886 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10109 B12096.75;19571 B12096.124;20328 B12096.78;21141 B12096.109;21237 B12096.79;28384 B12096.125;28860 B12096.82;31483 B12096.111;31600 B12096.83;32272 B12096.126;32473 B12096.86;33449 B12096.113;33750 B12096.87;38541 B12096.127;38670 B12096.90;39526 B12096.115;39709 B12096.91;29169 B12096.128;29873 B12096.94;33458 B12096.117;33760 B12096.95;37353 B12096.129;37466 B12096.98;39533 B12096.119;39729 B12096.99;41010 B12096.130;41088 B12096.102;41367 B12096.121;41424 B12096.103;41659 B12096.131;41764 B12096.106;41846 B12096.123;41886 B12096.107"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10105 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1021947) 67108864, degreeTerms% "10105 1;10108 -1;24261 -1;25033 -1;28376 -1;28851 -1;28384 -1;28860 -1;31483 -1;31600 -1;32755 -1;35109 -1;37327 -1;37448 -1;38541 -1;38670 -1;39526 -1;39709 -1;32772 -1;35124 -1;38549 -1;38677 -1;37353 -1;37466 -1;39533 -1;39729 -1;41177 -1;41479 -1;41649 -1;41754 -1;41659 -1;41764 -1;41846 -1;41886 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10108 B12096.75;24261 B12096.132;25033 B12096.80;28376 B12096.110;28851 B12096.81;28384 B12096.125;28860 B12096.82;31483 B12096.111;31600 B12096.83;32755 B12096.133;35109 B12096.88;37327 B12096.114;37448 B12096.89;38541 B12096.127;38670 B12096.90;39526 B12096.115;39709 B12096.91;32772 B12096.134;35124 B12096.96;38549 B12096.118;38677 B12096.97;37353 B12096.129;37466 B12096.98;39533 B12096.119;39729 B12096.99;41177 B12096.135;41479 B12096.104;41649 B12096.122;41754 B12096.105;41659 B12096.131;41764 B12096.106;41846 B12096.123;41886 B12096.107"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10105 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-590531) 67108864, degreeTerms% "10105 1;10107 -1;26554 -1;27698 -1;29145 -1;29864 -1;32272 -1;32473 -1;33449 -1;33750 -1;32755 -1;35109 -1;37327 -1;37448 -1;38541 -1;38670 -1;39526 -1;39709 -1;38812 -1;40905 -1;41002 -1;41081 -1;41010 -1;41088 -1;41367 -1;41424 -1;41177 -1;41479 -1;41649 -1;41754 -1;41659 -1;41764 -1;41846 -1;41886 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10107 B12096.75;26554 B12096.136;27698 B12096.84;29145 B12096.112;29864 B12096.85;32272 B12096.126;32473 B12096.86;33449 B12096.113;33750 B12096.87;32755 B12096.133;35109 B12096.88;37327 B12096.114;37448 B12096.89;38541 B12096.127;38670 B12096.90;39526 B12096.115;39709 B12096.91;38812 B12096.137;40905 B12096.100;41002 B12096.120;41081 B12096.101;41010 B12096.130;41088 B12096.102;41367 B12096.121;41424 B12096.103;41177 B12096.135;41479 B12096.104;41649 B12096.122;41754 B12096.105;41659 B12096.131;41764 B12096.106;41846 B12096.123;41886 B12096.107"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12192
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12208

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10105 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-81373) 8388608, degreeTerms% "10105 1;10106 -1;26585 -1;27706 -1;32281 -1;32481 -1;29169 -1;29873 -1;33458 -1;33760 -1;32772 -1;35124 -1;38549 -1;38677 -1;37353 -1;37466 -1;39533 -1;39729 -1;38812 -1;40905 -1;41002 -1;41081 -1;41010 -1;41088 -1;41367 -1;41424 -1;41177 -1;41479 -1;41649 -1;41754 -1;41659 -1;41764 -1;41846 -1;41886 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10106 B12096.75;26585 B12096.138;27706 B12096.92;32281 B12096.116;32481 B12096.93;29169 B12096.128;29873 B12096.94;33458 B12096.117;33760 B12096.95;32772 B12096.134;35124 B12096.96;38549 B12096.118;38677 B12096.97;37353 B12096.129;37466 B12096.98;39533 B12096.119;39729 B12096.99;38812 B12096.137;40905 B12096.100;41002 B12096.120;41081 B12096.101;41010 B12096.130;41088 B12096.102;41367 B12096.121;41424 B12096.103;41177 B12096.135;41479 B12096.104;41649 B12096.122;41754 B12096.105;41659 B12096.131;41764 B12096.106;41846 B12096.123;41886 B12096.107"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10112 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1025643) 67108864, degreeTerms% "10112 1;10116 -1;18353 -1;20331 -2;21238 -1;25017 -1;28864 -2;31602 -1;27701 -2;29877 -2;32495 -2;33786 -2;35087 -2;37449 -2;38683 -2;39735 -2;40900 -1;41090 -2;41425 -1;41461 -1;41767 -2;41887 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10116 B12096.139;18353 B12096.76;20331 B12096.77;20331 B12096.78;21238 B12096.79;25017 B12096.80;28864 B12096.81;28864 B12096.82;31602 B12096.83;27701 B12096.154;29877 B12096.141;32495 B12096.86;33786 B12096.87;35087 B12096.88;37449 B12096.89;38683 B12096.90;39735 B12096.91;27701 B12096.147;32495 B12096.93;29877 B12096.155;33786 B12096.95;35087 B12096.96;38683 B12096.97;37449 B12096.142;39735 B12096.99;40900 B12096.143;41090 B12096.156;41090 B12096.144;41425 B12096.103;41461 B12096.145;41767 B12096.105;41767 B12096.106;41887 B12096.107"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10112 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-34009) 8388608, degreeTerms% "10112 1;10115 -1;19590 -1;20331 -1;21142 -1;21238 -1;28388 -1;28864 -1;31485 -1;31602 -1;29188 -1;29877 -1;33473 -2;33786 -2;37328 -1;37449 -1;39539 -2;39735 -2;32295 -1;32495 -1;38555 -1;38683 -1;41025 -1;41090 -1;41368 -1;41425 -1;41662 -1;41767 -1;41847 -1;41887 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10115 B12096.139;19590 B12096.108;20331 B12096.77;21142 B12096.109;21238 B12096.79;28388 B12096.110;28864 B12096.81;31485 B12096.111;31602 B12096.83;29188 B12096.112;29877 B12096.141;33473 B12096.113;33786 B12096.87;37328 B12096.114;37449 B12096.89;39539 B12096.115;39735 B12096.91;32295 B12096.116;32495 B12096.93;33473 B12096.117;33786 B12096.95;38555 B12096.118;38683 B12096.97;39539 B12096.119;39735 B12096.99;41025 B12096.120;41090 B12096.156;41368 B12096.121;41425 B12096.103;41662 B12096.122;41767 B12096.105;41847 B12096.123;41887 B12096.107"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10112 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-34009) 8388608, degreeTerms% "10112 1;10115 -1;19590 -1;20331 -1;21142 -1;21238 -1;28388 -1;28864 -1;31485 -1;31602 -1;32295 -1;32495 -1;33473 -2;33786 -2;38555 -1;38683 -1;39539 -2;39735 -2;29188 -1;29877 -1;37328 -1;37449 -1;41025 -1;41090 -1;41368 -1;41425 -1;41662 -1;41767 -1;41847 -1;41887 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10115 B12096.139;19590 B12096.108;20331 B12096.77;21142 B12096.109;21238 B12096.79;28388 B12096.110;28864 B12096.81;31485 B12096.111;31602 B12096.83;29188 B12096.112;29877 B12096.141;33473 B12096.113;33786 B12096.87;37328 B12096.114;37449 B12096.89;39539 B12096.115;39735 B12096.91;32295 B12096.116;32495 B12096.93;33473 B12096.117;33786 B12096.95;38555 B12096.118;38683 B12096.97;39539 B12096.119;39735 B12096.99;41025 B12096.120;41090 B12096.156;41368 B12096.121;41425 B12096.103;41662 B12096.122;41767 B12096.105;41847 B12096.123;41887 B12096.107"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10112 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-589733) 33554432, degreeTerms% "10112 1;10114 -1;24237 -1;25017 -1;28388 -2;28864 -2;31485 -1;31602 -1;32708 -2;35087 -2;37328 -2;37449 -2;38555 -2;38683 -2;39539 -2;39735 -2;41143 -1;41461 -1;41662 -2;41767 -2;41847 -1;41887 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10114 B12096.139;24237 B12096.132;25017 B12096.80;28388 B12096.110;28864 B12096.81;28388 B12096.125;28864 B12096.82;31485 B12096.111;31602 B12096.83;32708 B12096.133;35087 B12096.88;37328 B12096.114;37449 B12096.89;38555 B12096.127;38683 B12096.90;39539 B12096.115;39735 B12096.91;32708 B12096.134;35087 B12096.96;38555 B12096.118;38683 B12096.97;37328 B12096.129;37449 B12096.142;39539 B12096.119;39735 B12096.99;41143 B12096.135;41461 B12096.145;41662 B12096.122;41767 B12096.105;41662 B12096.131;41767 B12096.106;41847 B12096.123;41887 B12096.107"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10112 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (10203) 8388608, degreeTerms% "10112 1;10113 -1;26576 -1;27701 -1;29188 -1;29877 -1;32295 -1;32495 -1;33473 -1;33786 -1;32708 -1;35087 -1;37328 -1;37449 -1;38555 -1;38683 -1;39539 -1;39735 -1;38823 -1;40900 -1;41025 -2;41090 -2;41368 -1;41425 -1;41143 -1;41461 -1;41662 -2;41767 -2;41847 -1;41887 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10113 B12096.139;26576 B12096.136;27701 B12096.154;29188 B12096.112;29877 B12096.141;32295 B12096.126;32495 B12096.86;33473 B12096.113;33786 B12096.87;32708 B12096.133;35087 B12096.88;37328 B12096.114;37449 B12096.89;38555 B12096.127;38683 B12096.90;39539 B12096.115;39735 B12096.91;38823 B12096.137;40900 B12096.143;41025 B12096.120;41090 B12096.156;41025 B12096.130;41090 B12096.144;41368 B12096.121;41425 B12096.103;41143 B12096.135;41461 B12096.145;41662 B12096.122;41767 B12096.105;41662 B12096.131;41767 B12096.106;41847 B12096.123;41887 B12096.107"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10112 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (10203) 8388608, degreeTerms% "10112 1;10113 -1;26576 -1;27701 -1;32295 -1;32495 -1;29188 -1;29877 -1;33473 -1;33786 -1;32708 -1;35087 -1;38555 -1;38683 -1;37328 -1;37449 -1;39539 -1;39735 -1;38823 -1;40900 -1;41025 -2;41090 -2;41368 -1;41425 -1;41143 -1;41461 -1;41662 -2;41767 -2;41847 -1;41887 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10113 B12096.139;26576 B12096.136;27701 B12096.154;29188 B12096.112;29877 B12096.141;32295 B12096.126;32495 B12096.86;33473 B12096.113;33786 B12096.87;32708 B12096.133;35087 B12096.88;37328 B12096.114;37449 B12096.89;38555 B12096.127;38683 B12096.90;39539 B12096.115;39735 B12096.91;38823 B12096.137;40900 B12096.143;41025 B12096.120;41090 B12096.156;41025 B12096.130;41090 B12096.144;41368 B12096.121;41425 B12096.103;41143 B12096.135;41461 B12096.145;41662 B12096.122;41767 B12096.105;41662 B12096.131;41767 B12096.106;41847 B12096.123;41887 B12096.107"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10117 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1019579) 67108864, degreeTerms% "10117 1;10123 -1;18354 -1;20332 -1;20333 -1;21240 -1;25019 -1;28866 -1;28867 -1;31604 -1;27692 -1;29868 -1;32487 -1;33777 -1;35088 -1;37450 -1;38684 -1;39736 -1;27703 -1;32496 -1;29879 -1;33787 -1;35090 -1;38685 -1;37453 -1;39737 -1;40901 -1;41091 -1;41092 -1;41426 -1;41462 -1;41768 -1;41769 -1;41888 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10123 B12096.75;18354 B12096.76;20332 B12096.77;20333 B12096.78;21240 B12096.79;25019 B12096.80;28866 B12096.81;28867 B12096.82;31604 B12096.83;27692 B12096.154;29868 B12096.141;32487 B12096.86;33777 B12096.87;35088 B12096.88;37450 B12096.89;38684 B12096.90;39736 B12096.91;27703 B12096.147;32496 B12096.93;29879 B12096.155;33787 B12096.95;35090 B12096.96;38685 B12096.97;37453 B12096.142;39737 B12096.99;40901 B12096.157;41091 B12096.101;41092 B12096.144;41426 B12096.103;41462 B12096.145;41768 B12096.105;41769 B12096.106;41888 B12096.107"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10117 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-22087) 2097152, degreeTerms% "10117 1;10122 -1;19591 -1;20332 -1;21143 -1;21240 -1;28389 -1;28866 -1;31486 -1;31604 -1;29177 -1;29868 -1;33464 -1;33777 -1;37329 -1;37450 -1;39540 -1;39736 -1;32296 -1;32496 -1;33474 -1;33787 -1;38557 -1;38685 -1;39541 -1;39737 -1;41016 -1;41091 -1;41369 -1;41426 -1;41663 -1;41768 -1;41848 -1;41888 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10122 B12096.75;19591 B12096.108;20332 B12096.77;21143 B12096.109;21240 B12096.79;28389 B12096.110;28866 B12096.81;31486 B12096.111;31604 B12096.83;29177 B12096.112;29868 B12096.141;33464 B12096.113;33777 B12096.87;37329 B12096.114;37450 B12096.89;39540 B12096.115;39736 B12096.91;32296 B12096.116;32496 B12096.93;33474 B12096.117;33787 B12096.95;38557 B12096.118;38685 B12096.97;39541 B12096.119;39737 B12096.99;41016 B12096.120;41091 B12096.101;41369 B12096.121;41426 B12096.103;41663 B12096.122;41768 B12096.105;41848 B12096.123;41888 B12096.107"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10117 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-946119) 67108864, degreeTerms% "10117 1;10121 -1;19592 -1;20333 -1;21143 -1;21240 -1;28390 -1;28867 -1;31486 -1;31604 -1;32287 -1;32487 -1;33464 -1;33777 -1;38556 -1;38684 -1;39540 -1;39736 -1;29189 -1;29879 -1;33474 -1;33787 -1;37331 -1;37453 -1;39541 -1;39737 -1;41026 -1;41092 -1;41369 -1;41426 -1;41664 -1;41769 -1;41848 -1;41888 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10121 B12096.75;19592 B12096.124;20333 B12096.78;21143 B12096.109;21240 B12096.79;28390 B12096.125;28867 B12096.82;31486 B12096.111;31604 B12096.83;32287 B12096.126;32487 B12096.86;33464 B12096.113;33777 B12096.87;38556 B12096.127;38684 B12096.90;39540 B12096.115;39736 B12096.91;29189 B12096.128;29879 B12096.155;33474 B12096.117;33787 B12096.95;37331 B12096.129;37453 B12096.142;39541 B12096.119;39737 B12096.99;41026 B12096.130;41092 B12096.144;41369 B12096.121;41426 B12096.103;41664 B12096.131;41769 B12096.106;41848 B12096.123;41888 B12096.107"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10117 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-379833) 33554432, degreeTerms% "10117 1;10120 -1;24241 -1;25019 -1;28389 -1;28866 -1;28390 -1;28867 -1;31486 -1;31604 -1;32712 -1;35088 -1;37329 -1;37450 -1;38556 -1;38684 -1;39540 -1;39736 -1;32716 -1;35090 -1;38557 -1;38685 -1;37331 -1;37453 -1;39541 -1;39737 -1;41146 -1;41462 -1;41663 -1;41768 -1;41664 -1;41769 -1;41848 -1;41888 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10120 B12096.75;24241 B12096.132;25019 B12096.80;28389 B12096.110;28866 B12096.81;28390 B12096.125;28867 B12096.82;31486 B12096.111;31604 B12096.83;32712 B12096.133;35088 B12096.88;37329 B12096.114;37450 B12096.89;38556 B12096.127;38684 B12096.90;39540 B12096.115;39736 B12096.91;32716 B12096.134;35090 B12096.96;38557 B12096.118;38685 B12096.97;37331 B12096.129;37453 B12096.142;39541 B12096.119;39737 B12096.99;41146 B12096.135;41462 B12096.145;41663 B12096.122;41768 B12096.105;41664 B12096.131;41769 B12096.106;41848 B12096.123;41888 B12096.107"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10117 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-854509) 67108864, degreeTerms% "10117 1;10119 -1;26546 -1;27692 -1;29177 -1;29868 -1;32287 -1;32487 -1;33464 -1;33777 -1;32712 -1;35088 -1;37329 -1;37450 -1;38556 -1;38684 -1;39540 -1;39736 -1;38802 -1;40901 -1;41016 -1;41091 -1;41026 -1;41092 -1;41369 -1;41426 -1;41146 -1;41462 -1;41663 -1;41768 -1;41664 -1;41769 -1;41848 -1;41888 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10119 B12096.75;26546 B12096.136;27692 B12096.154;29177 B12096.112;29868 B12096.141;32287 B12096.126;32487 B12096.86;33464 B12096.113;33777 B12096.87;32712 B12096.133;35088 B12096.88;37329 B12096.114;37450 B12096.89;38556 B12096.127;38684 B12096.90;39540 B12096.115;39736 B12096.91;38802 B12096.137;40901 B12096.157;41016 B12096.120;41091 B12096.101;41026 B12096.130;41092 B12096.144;41369 B12096.121;41426 B12096.103;41146 B12096.135;41462 B12096.145;41663 B12096.122;41768 B12096.105;41664 B12096.131;41769 B12096.106;41848 B12096.123;41888 B12096.107"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10117 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1382779) 67108864, degreeTerms% "10117 1;10118 -1;26578 -1;27703 -1;32296 -1;32496 -1;29189 -1;29879 -1;33474 -1;33787 -1;32716 -1;35090 -1;38557 -1;38685 -1;37331 -1;37453 -1;39541 -1;39737 -1;38802 -1;40901 -1;41016 -1;41091 -1;41026 -1;41092 -1;41369 -1;41426 -1;41146 -1;41462 -1;41663 -1;41768 -1;41664 -1;41769 -1;41848 -1;41888 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10118 B12096.75;26578 B12096.138;27703 B12096.147;32296 B12096.116;32496 B12096.93;29189 B12096.128;29879 B12096.155;33474 B12096.117;33787 B12096.95;32716 B12096.134;35090 B12096.96;38557 B12096.118;38685 B12096.97;37331 B12096.129;37453 B12096.142;39541 B12096.119;39737 B12096.99;38802 B12096.137;40901 B12096.157;41016 B12096.120;41091 B12096.101;41026 B12096.130;41092 B12096.144;41369 B12096.121;41426 B12096.103;41146 B12096.135;41462 B12096.145;41663 B12096.122;41768 B12096.105;41664 B12096.131;41769 B12096.106;41848 B12096.123;41888 B12096.107"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10124 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (32093) 16777216, degreeTerms% "10124 1;10130 -1;18356 -1;20334 -1;20336 -1;21241 -1;25021 -1;28868 -1;28871 -1;31605 -1;27707 -1;29880 -1;32497 -1;33789 -1;35092 -1;37454 -1;38686 -1;39739 -1;27709 -1;32500 -1;29885 -1;33793 -1;35093 -1;38689 -1;37458 -1;39744 -1;40904 -1;41096 -1;41098 -1;41429 -1;41466 -1;41774 -1;41776 -1;41891 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10130 B12096.75;18356 B12096.76;20334 B12096.77;20336 B12096.78;21241 B12096.79;25021 B12096.80;28868 B12096.81;28871 B12096.82;31605 B12096.83;27707 B12096.154;29880 B12096.141;32497 B12096.86;33789 B12096.87;35092 B12096.88;37454 B12096.89;38686 B12096.90;39739 B12096.91;27709 B12096.147;32500 B12096.93;29885 B12096.155;33793 B12096.95;35093 B12096.96;38689 B12096.97;37458 B12096.142;39744 B12096.99;40904 B12096.143;41096 B12096.156;41098 B12096.144;41429 B12096.103;41466 B12096.145;41774 B12096.105;41776 B12096.106;41891 B12096.107"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10124 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (85791) 16777216, degreeTerms% "10124 1;10129 -1;19564 -1;20334 -1;21144 -1;21241 -1;28391 -1;28868 -1;31487 -1;31605 -1;29153 -1;29880 -1;33476 -1;33789 -1;37332 -1;37454 -1;39543 -1;39739 -1;32301 -1;32500 -1;33480 -1;33793 -1;38561 -1;38689 -1;39548 -1;39744 -1;41028 -1;41096 -1;41372 -1;41429 -1;41669 -1;41774 -1;41851 -1;41891 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10129 B12096.75;19564 B12096.108;20334 B12096.77;21144 B12096.109;21241 B12096.79;28391 B12096.110;28868 B12096.81;31487 B12096.111;31605 B12096.83;29153 B12096.112;29880 B12096.141;33476 B12096.113;33789 B12096.87;37332 B12096.114;37454 B12096.89;39543 B12096.115;39739 B12096.91;32301 B12096.116;32500 B12096.93;33480 B12096.117;33793 B12096.95;38561 B12096.118;38689 B12096.97;39548 B12096.119;39744 B12096.99;41028 B12096.120;41096 B12096.156;41372 B12096.121;41429 B12096.103;41669 B12096.122;41774 B12096.105;41851 B12096.123;41891 B12096.107"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1887, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10124 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (16367) 8388608, degreeTerms% "10124 1;10128 -1;19593 -1;20336 -1;21144 -1;21241 -1;28394 -1;28871 -1;31487 -1;31605 -1;32297 -1;32497 -1;33476 -1;33789 -1;38558 -1;38686 -1;39543 -1;39739 -1;29192 -1;29885 -1;33480 -1;33793 -1;37336 -1;37458 -1;39548 -1;39744 -1;41033 -1;41098 -1;41372 -1;41429 -1;41671 -1;41776 -1;41851 -1;41891 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10128 B12096.75;19593 B12096.124;20336 B12096.78;21144 B12096.109;21241 B12096.79;28394 B12096.125;28871 B12096.82;31487 B12096.111;31605 B12096.83;32297 B12096.126;32497 B12096.86;33476 B12096.113;33789 B12096.87;38558 B12096.127;38686 B12096.90;39543 B12096.115;39739 B12096.91;29192 B12096.128;29885 B12096.155;33480 B12096.117;33793 B12096.95;37336 B12096.129;37458 B12096.142;39548 B12096.119;39744 B12096.99;41033 B12096.130;41098 B12096.144;41372 B12096.121;41429 B12096.103;41671 B12096.131;41776 B12096.106;41851 B12096.123;41891 B12096.107"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01887.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12208
end
