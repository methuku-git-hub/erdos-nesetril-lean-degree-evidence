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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows17088
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P027
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069
public import ENReplay.Keys.P070
public import ENReplay.Keys.P071
public import ENReplay.Keys.P073
public import ENReplay.Keys.P074
public import ENReplay.Keys.P075
public import ENReplay.Keys.P076
public import ENReplay.Keys.P077

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows17152

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14906 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-852159) 67108864, degreeTerms% "14906 1;14912 -1;26386 -1;30149 -1;30161 -1;36347 -1;33755 -1;36518 -1;41416 -1;42670 -1;33766 -1;41407 -1;36537 -1;42684 -1;45267 -1;45960 -1;45971 -1;46785 -1;37441 -1;41729 -1;41744 -1;46043 -1;42284 -1;43195 -1;46512 -1;46963 -1;42285 -1;46524 -1;43215 -1;46985 -1;47338 -1;47436 -1;47451 -1;47564 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14912 B17088.80;26386 B17088.81;30149 B17088.82;30161 B17088.83;36347 B17088.84;33755 B17088.85;36518 B17088.86;41416 B17088.87;42670 B17088.88;33766 B17088.89;41407 B17088.149;36537 B17088.91;42684 B17088.92;45267 B17088.93;45960 B17088.94;45971 B17088.95;46785 B17088.96;37441 B17088.97;41729 B17088.98;41744 B17088.99;46043 B17088.100;42284 B17088.101;43195 B17088.102;46512 B17088.103;46963 B17088.104;42285 B17088.147;46524 B17088.150;43215 B17088.107;46985 B17088.108;47338 B17088.154;47436 B17088.110;47451 B17088.111;47564 B17088.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14906 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-251417) 16777216, degreeTerms% "14906 1;14911 -1;27126 -1;30149 -1;33993 -1;36347 -1;34205 -1;36518 -1;41983 -1;42670 -1;39054 -1;41407 -1;42010 -1;42684 -1;45464 -1;45960 -1;46578 -1;46785 -1;39362 -1;41729 -1;45375 -1;46043 -1;42569 -1;43195 -1;46667 -1;46963 -1;46236 -1;46524 -1;46736 -1;46985 -1;47369 -1;47436 -1;47509 -1;47564 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14911 B17088.80;27126 B17088.113;30149 B17088.82;33993 B17088.114;36347 B17088.84;34205 B17088.115;36518 B17088.86;41983 B17088.116;42670 B17088.88;39054 B17088.117;41407 B17088.149;42010 B17088.118;42684 B17088.92;45464 B17088.119;45960 B17088.94;46578 B17088.120;46785 B17088.96;39362 B17088.121;41729 B17088.98;45375 B17088.122;46043 B17088.100;42569 B17088.123;43195 B17088.102;46667 B17088.124;46963 B17088.104;46236 B17088.125;46524 B17088.150;46736 B17088.126;46985 B17088.108;47369 B17088.127;47436 B17088.110;47509 B17088.128;47564 B17088.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14906 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-547085) 33554432, degreeTerms% "14906 1;14910 -1;27171 -1;30161 -1;33993 -1;36347 -1;39110 -1;41416 -1;41983 -1;42670 -1;34277 -1;36537 -1;42010 -1;42684 -1;45519 -1;45971 -1;46578 -1;46785 -1;39404 -1;41744 -1;45375 -1;46043 -1;46227 -1;46512 -1;46667 -1;46963 -1;42651 -1;43215 -1;46736 -1;46985 -1;47390 -1;47451 -1;47509 -1;47564 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14910 B17088.80;27171 B17088.129;30161 B17088.83;33993 B17088.114;36347 B17088.84;39110 B17088.130;41416 B17088.87;41983 B17088.116;42670 B17088.88;34277 B17088.131;36537 B17088.91;42010 B17088.118;42684 B17088.92;45519 B17088.132;45971 B17088.95;46578 B17088.120;46785 B17088.96;39404 B17088.133;41744 B17088.99;45375 B17088.122;46043 B17088.100;46227 B17088.134;46512 B17088.103;46667 B17088.124;46963 B17088.104;42651 B17088.135;43215 B17088.107;46736 B17088.126;46985 B17088.108;47390 B17088.136;47451 B17088.111;47509 B17088.128;47564 B17088.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14906 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-131731) 8388608, degreeTerms% "14906 1;14909 -1;31061 -1;33755 -1;34205 -1;36518 -1;39110 -1;41416 -1;41983 -1;42670 -1;44218 -1;45267 -1;45464 -1;45960 -1;45519 -1;45971 -1;46578 -1;46785 -1;40054 -1;42284 -1;42569 -1;43195 -1;46227 -1;46512 -1;46667 -1;46963 -1;46607 -1;47338 -1;47369 -1;47436 -1;47390 -1;47451 -1;47509 -1;47564 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14909 B17088.80;31061 B17088.137;33755 B17088.85;34205 B17088.115;36518 B17088.86;39110 B17088.130;41416 B17088.87;41983 B17088.116;42670 B17088.88;44218 B17088.138;45267 B17088.93;45464 B17088.119;45960 B17088.94;45519 B17088.132;45971 B17088.95;46578 B17088.120;46785 B17088.96;40054 B17088.139;42284 B17088.101;42569 B17088.123;43195 B17088.102;46227 B17088.134;46512 B17088.103;46667 B17088.124;46963 B17088.104;46607 B17088.140;47338 B17088.154;47369 B17088.127;47436 B17088.110;47390 B17088.136;47451 B17088.111;47509 B17088.128;47564 B17088.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14906 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-11693) 1048576, degreeTerms% "14906 1;14908 -1;31068 -1;33766 -1;39054 -1;41407 -1;34277 -1;36537 -1;42010 -1;42684 -1;44218 -1;45267 -1;45464 -1;45960 -1;45519 -1;45971 -1;46578 -1;46785 -1;40055 -1;42285 -1;46236 -1;46524 -1;42651 -1;43215 -1;46736 -1;46985 -1;46607 -1;47338 -1;47369 -1;47436 -1;47390 -1;47451 -1;47509 -1;47564 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14908 B17088.80;31068 B17088.141;33766 B17088.89;39054 B17088.117;41407 B17088.149;34277 B17088.131;36537 B17088.91;42010 B17088.118;42684 B17088.92;44218 B17088.138;45267 B17088.93;45464 B17088.119;45960 B17088.94;45519 B17088.132;45971 B17088.95;46578 B17088.120;46785 B17088.96;40055 B17088.142;42285 B17088.147;46236 B17088.125;46524 B17088.150;42651 B17088.135;43215 B17088.107;46736 B17088.126;46985 B17088.108;46607 B17088.140;47338 B17088.154;47369 B17088.127;47436 B17088.110;47390 B17088.136;47451 B17088.111;47509 B17088.128;47564 B17088.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14906 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-64427) 4194304, degreeTerms% "14906 1;14907 -1;36820 -1;37441 -1;39362 -1;41729 -1;39404 -1;41744 -1;45375 -1;46043 -1;40054 -1;42284 -1;42569 -1;43195 -1;46227 -1;46512 -1;46667 -1;46963 -1;40055 -1;42285 -1;46236 -1;46524 -1;42651 -1;43215 -1;46736 -1;46985 -1;46607 -1;47338 -1;47369 -1;47436 -1;47390 -1;47451 -1;47509 -1;47564 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14907 B17088.80;36820 B17088.143;37441 B17088.97;39362 B17088.121;41729 B17088.98;39404 B17088.133;41744 B17088.99;45375 B17088.122;46043 B17088.100;40054 B17088.139;42284 B17088.101;42569 B17088.123;43195 B17088.102;46227 B17088.134;46512 B17088.103;46667 B17088.124;46963 B17088.104;40055 B17088.142;42285 B17088.147;46236 B17088.125;46524 B17088.150;42651 B17088.135;43215 B17088.107;46736 B17088.126;46985 B17088.108;46607 B17088.140;47338 B17088.154;47369 B17088.127;47436 B17088.110;47390 B17088.136;47451 B17088.111;47509 B17088.128;47564 B17088.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14913 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-667509) 33554432, degreeTerms% "14913 1;14919 -1;26388 -1;30151 -1;30163 -1;36348 -1;33761 -1;36520 -1;41417 -1;42671 -1;33772 -1;41408 -1;36539 -1;42685 -1;45268 -1;45961 -1;45972 -1;46786 -1;37457 -1;41735 -1;41771 -1;46045 -1;42292 -1;43199 -1;46514 -1;46965 -1;42301 -1;46526 -1;43227 -1;46987 -1;47340 -1;47439 -1;47456 -1;47570 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14919 B17088.80;26388 B17088.81;30151 B17088.82;30163 B17088.83;36348 B17088.84;33761 B17088.85;36520 B17088.86;41417 B17088.87;42671 B17088.88;33772 B17088.89;41408 B17088.90;36539 B17088.91;42685 B17088.92;45268 B17088.93;45961 B17088.94;45972 B17088.95;46786 B17088.96;37457 B17088.97;41735 B17088.98;41771 B17088.99;46045 B17088.100;42292 B17088.101;43199 B17088.102;46514 B17088.103;46965 B17088.104;42301 B17088.105;46526 B17088.106;43227 B17088.107;46987 B17088.108;47340 B17088.144;47439 B17088.110;47456 B17088.111;47570 B17088.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14913 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2157607) 67108864, degreeTerms% "14913 1;14918 -1;27119 -1;30151 -1;33976 -1;36348 -1;34196 -1;36520 -1;41976 -1;42671 -1;39046 -1;41408 -1;41980 -1;42685 -1;45457 -1;45961 -1;46575 -1;46786 -1;39359 -1;41735 -1;45349 -1;46045 -1;42562 -1;43199 -1;46661 -1;46965 -1;46236 -1;46526 -1;46680 -1;46987 -1;47369 -1;47439 -1;47515 -1;47570 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14918 B17088.80;27119 B17088.113;30151 B17088.82;33976 B17088.114;36348 B17088.84;34196 B17088.115;36520 B17088.86;41976 B17088.116;42671 B17088.88;39046 B17088.117;41408 B17088.90;41980 B17088.155;42685 B17088.92;45457 B17088.119;45961 B17088.94;46575 B17088.156;46786 B17088.96;39359 B17088.121;41735 B17088.98;45349 B17088.122;46045 B17088.100;42562 B17088.123;43199 B17088.102;46661 B17088.124;46965 B17088.104;46236 B17088.157;46526 B17088.106;46680 B17088.126;46987 B17088.108;47369 B17088.158;47439 B17088.110;47515 B17088.128;47570 B17088.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14913 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-642879) 33554432, degreeTerms% "14913 1;14917 -1;27134 -1;30163 -1;33976 -1;36348 -1;39063 -1;41417 -1;41976 -1;42671 -1;34216 -1;36539 -1;41980 -1;42685 -1;45474 -1;45972 -1;46575 -1;46786 -1;39377 -1;41771 -1;45349 -1;46045 -1;46229 -1;46514 -1;46661 -1;46965 -1;42595 -1;43227 -1;46680 -1;46987 -1;47392 -1;47456 -1;47515 -1;47570 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14917 B17088.80;27134 B17088.129;30163 B17088.83;33976 B17088.114;36348 B17088.84;39063 B17088.130;41417 B17088.87;41976 B17088.116;42671 B17088.88;34216 B17088.131;36539 B17088.91;41980 B17088.155;42685 B17088.92;45474 B17088.132;45972 B17088.95;46575 B17088.156;46786 B17088.96;39377 B17088.133;41771 B17088.99;45349 B17088.122;46045 B17088.100;46229 B17088.134;46514 B17088.103;46661 B17088.124;46965 B17088.104;42595 B17088.135;43227 B17088.107;46680 B17088.126;46987 B17088.108;47392 B17088.136;47456 B17088.111;47515 B17088.128;47570 B17088.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14913 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1483467) 67108864, degreeTerms% "14913 1;14916 -1;31063 -1;33761 -1;34196 -1;36520 -1;39063 -1;41417 -1;41976 -1;42671 -1;44219 -1;45268 -1;45457 -1;45961 -1;45474 -1;45972 -1;46575 -1;46786 -1;40083 -1;42292 -1;42562 -1;43199 -1;46229 -1;46514 -1;46661 -1;46965 -1;46658 -1;47340 -1;47369 -1;47439 -1;47392 -1;47456 -1;47515 -1;47570 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14916 B17088.80;31063 B17088.137;33761 B17088.85;34196 B17088.115;36520 B17088.86;39063 B17088.130;41417 B17088.87;41976 B17088.116;42671 B17088.88;44219 B17088.138;45268 B17088.93;45457 B17088.119;45961 B17088.94;45474 B17088.132;45972 B17088.95;46575 B17088.156;46786 B17088.96;40083 B17088.139;42292 B17088.101;42562 B17088.123;43199 B17088.102;46229 B17088.134;46514 B17088.103;46661 B17088.124;46965 B17088.104;46658 B17088.140;47340 B17088.144;47369 B17088.158;47439 B17088.110;47392 B17088.136;47456 B17088.111;47515 B17088.128;47570 B17088.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14913 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1300087) 67108864, degreeTerms% "14913 1;14915 -1;31070 -1;33772 -1;39046 -1;41408 -1;34216 -1;36539 -1;41980 -1;42685 -1;44219 -1;45268 -1;45457 -1;45961 -1;45474 -1;45972 -1;46575 -1;46786 -1;40087 -1;42301 -1;46236 -1;46526 -1;42595 -1;43227 -1;46680 -1;46987 -1;46658 -1;47340 -1;47369 -1;47439 -1;47392 -1;47456 -1;47515 -1;47570 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14915 B17088.80;31070 B17088.141;33772 B17088.89;39046 B17088.117;41408 B17088.90;34216 B17088.131;36539 B17088.91;41980 B17088.155;42685 B17088.92;44219 B17088.138;45268 B17088.93;45457 B17088.119;45961 B17088.94;45474 B17088.132;45972 B17088.95;46575 B17088.156;46786 B17088.96;40087 B17088.142;42301 B17088.105;46236 B17088.157;46526 B17088.106;42595 B17088.135;43227 B17088.107;46680 B17088.126;46987 B17088.108;46658 B17088.140;47340 B17088.144;47369 B17088.158;47439 B17088.110;47392 B17088.136;47456 B17088.111;47515 B17088.128;47570 B17088.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14913 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-614295) 33554432, degreeTerms% "14913 1;14914 -1;36846 -1;37457 -1;39359 -1;41735 -1;39377 -1;41771 -1;45349 -1;46045 -1;40083 -1;42292 -1;42562 -1;43199 -1;46229 -1;46514 -1;46661 -1;46965 -1;40087 -1;42301 -1;46236 -1;46526 -1;42595 -1;43227 -1;46680 -1;46987 -1;46658 -1;47340 -1;47369 -1;47439 -1;47392 -1;47456 -1;47515 -1;47570 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14914 B17088.80;36846 B17088.143;37457 B17088.97;39359 B17088.121;41735 B17088.98;39377 B17088.133;41771 B17088.99;45349 B17088.122;46045 B17088.100;40083 B17088.139;42292 B17088.101;42562 B17088.123;43199 B17088.102;46229 B17088.134;46514 B17088.103;46661 B17088.124;46965 B17088.104;40087 B17088.142;42301 B17088.105;46236 B17088.157;46526 B17088.106;42595 B17088.135;43227 B17088.107;46680 B17088.126;46987 B17088.108;46658 B17088.140;47340 B17088.144;47369 B17088.158;47439 B17088.110;47392 B17088.136;47456 B17088.111;47515 B17088.128;47570 B17088.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14920 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-810405) 67108864, degreeTerms% "14920 1;14926 -1;26389 -1;30152 -1;30167 -1;36349 -1;33763 -1;36522 -1;41421 -1;42673 -1;33769 -1;41408 -1;36542 -1;42689 -1;45269 -1;45962 -1;45975 -1;46788 -1;37458 -1;41736 -1;41776 -1;46047 -1;42293 -1;43200 -1;46516 -1;46967 -1;42298 -1;46526 -1;43230 -1;46991 -1;47341 -1;47441 -1;47459 -1;47571 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14926 B17088.80;26389 B17088.81;30152 B17088.82;30167 B17088.83;36349 B17088.84;33763 B17088.85;36522 B17088.86;41421 B17088.87;42673 B17088.88;33769 B17088.89;41408 B17088.149;36542 B17088.91;42689 B17088.92;45269 B17088.93;45962 B17088.94;45975 B17088.95;46788 B17088.96;37458 B17088.97;41736 B17088.98;41776 B17088.99;46047 B17088.100;42293 B17088.101;43200 B17088.102;46516 B17088.103;46967 B17088.104;42298 B17088.105;46526 B17088.150;43230 B17088.107;46991 B17088.108;47341 B17088.109;47441 B17088.110;47459 B17088.111;47571 B17088.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14920 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-920147) 67108864, degreeTerms% "14920 1;14925 -1;27120 -1;30152 -1;33984 -1;36349 -1;34198 -1;36522 -1;41978 -1;42673 -1;39033 -1;41408 -1;42008 -1;42689 -1;45458 -1;45962 -1;46577 -1;46788 -1;39360 -1;41736 -1;45370 -1;46047 -1;42564 -1;43200 -1;46664 -1;46967 -1;46204 -1;46526 -1;46738 -1;46991 -1;47370 -1;47441 -1;47516 -1;47571 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14925 B17088.80;27120 B17088.113;30152 B17088.82;33984 B17088.114;36349 B17088.84;34198 B17088.115;36522 B17088.86;41978 B17088.116;42673 B17088.88;39033 B17088.117;41408 B17088.149;42008 B17088.155;42689 B17088.92;45458 B17088.119;45962 B17088.94;46577 B17088.156;46788 B17088.96;39360 B17088.121;41736 B17088.98;45370 B17088.122;46047 B17088.100;42564 B17088.123;43200 B17088.102;46664 B17088.124;46967 B17088.104;46204 B17088.157;46526 B17088.150;46738 B17088.126;46991 B17088.108;47370 B17088.158;47441 B17088.110;47516 B17088.128;47571 B17088.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14920 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-219617) 16777216, degreeTerms% "14920 1;14924 -1;27172 -1;30167 -1;33984 -1;36349 -1;39111 -1;41421 -1;41978 -1;42673 -1;34261 -1;36542 -1;42008 -1;42689 -1;45520 -1;45975 -1;46577 -1;46788 -1;39428 -1;41776 -1;45370 -1;46047 -1;46231 -1;46516 -1;46664 -1;46967 -1;42633 -1;43230 -1;46738 -1;46991 -1;47398 -1;47459 -1;47516 -1;47571 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14924 B17088.80;27172 B17088.129;30167 B17088.83;33984 B17088.114;36349 B17088.84;39111 B17088.130;41421 B17088.87;41978 B17088.116;42673 B17088.88;34261 B17088.131;36542 B17088.91;42008 B17088.155;42689 B17088.92;45520 B17088.132;45975 B17088.95;46577 B17088.156;46788 B17088.96;39428 B17088.133;41776 B17088.99;45370 B17088.122;46047 B17088.100;46231 B17088.134;46516 B17088.103;46664 B17088.124;46967 B17088.104;42633 B17088.135;43230 B17088.107;46738 B17088.126;46991 B17088.108;47398 B17088.136;47459 B17088.111;47516 B17088.128;47571 B17088.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14920 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1112939) 67108864, degreeTerms% "14920 1;14923 -1;31065 -1;33763 -1;34198 -1;36522 -1;39111 -1;41421 -1;41978 -1;42673 -1;44203 -1;45269 -1;45458 -1;45962 -1;45520 -1;45975 -1;46577 -1;46788 -1;40084 -1;42293 -1;42564 -1;43200 -1;46231 -1;46516 -1;46664 -1;46967 -1;46649 -1;47341 -1;47370 -1;47441 -1;47398 -1;47459 -1;47516 -1;47571 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14923 B17088.80;31065 B17088.137;33763 B17088.85;34198 B17088.115;36522 B17088.86;39111 B17088.130;41421 B17088.87;41978 B17088.116;42673 B17088.88;44203 B17088.152;45269 B17088.93;45458 B17088.119;45962 B17088.94;45520 B17088.132;45975 B17088.95;46577 B17088.156;46788 B17088.96;40084 B17088.139;42293 B17088.101;42564 B17088.123;43200 B17088.102;46231 B17088.134;46516 B17088.103;46664 B17088.124;46967 B17088.104;46649 B17088.153;47341 B17088.109;47370 B17088.158;47441 B17088.110;47398 B17088.136;47459 B17088.111;47516 B17088.128;47571 B17088.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17152
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17168

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14920 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-204261) 16777216, degreeTerms% "14920 1;14922 -1;31033 -1;33769 -1;39033 -1;41408 -1;34261 -1;36542 -1;42008 -1;42689 -1;44203 -1;45269 -1;45458 -1;45962 -1;45520 -1;45975 -1;46577 -1;46788 -1;40025 -1;42298 -1;46204 -1;46526 -1;42633 -1;43230 -1;46738 -1;46991 -1;46649 -1;47341 -1;47370 -1;47441 -1;47398 -1;47459 -1;47516 -1;47571 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14922 B17088.80;31033 B17088.141;33769 B17088.89;39033 B17088.117;41408 B17088.149;34261 B17088.131;36542 B17088.91;42008 B17088.155;42689 B17088.92;44203 B17088.152;45269 B17088.93;45458 B17088.119;45962 B17088.94;45520 B17088.132;45975 B17088.95;46577 B17088.156;46788 B17088.96;40025 B17088.142;42298 B17088.105;46204 B17088.157;46526 B17088.150;42633 B17088.135;43230 B17088.107;46738 B17088.126;46991 B17088.108;46649 B17088.153;47341 B17088.109;47370 B17088.158;47441 B17088.110;47398 B17088.136;47459 B17088.111;47516 B17088.128;47571 B17088.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14920 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-866355) 67108864, degreeTerms% "14920 1;14921 -1;36847 -1;37458 -1;39360 -1;41736 -1;39428 -1;41776 -1;45370 -1;46047 -1;40084 -1;42293 -1;42564 -1;43200 -1;46231 -1;46516 -1;46664 -1;46967 -1;40025 -1;42298 -1;46204 -1;46526 -1;42633 -1;43230 -1;46738 -1;46991 -1;46649 -1;47341 -1;47370 -1;47441 -1;47398 -1;47459 -1;47516 -1;47571 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14921 B17088.80;36847 B17088.143;37458 B17088.97;39360 B17088.121;41736 B17088.98;39428 B17088.133;41776 B17088.99;45370 B17088.122;46047 B17088.100;40084 B17088.139;42293 B17088.101;42564 B17088.123;43200 B17088.102;46231 B17088.134;46516 B17088.103;46664 B17088.124;46967 B17088.104;40025 B17088.142;42298 B17088.105;46204 B17088.157;46526 B17088.150;42633 B17088.135;43230 B17088.107;46738 B17088.126;46991 B17088.108;46649 B17088.153;47341 B17088.109;47370 B17088.158;47441 B17088.110;47398 B17088.136;47459 B17088.111;47516 B17088.128;47571 B17088.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14927 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-355151) 33554432, degreeTerms% "14927 1;14933 -1;26390 -1;30153 -1;30168 -1;36350 -1;33762 -1;36521 -1;41422 -1;42674 -1;33775 -1;41409 -1;36544 -1;42691 -1;45270 -1;45963 -1;45976 -1;46789 -1;37454 -1;41734 -1;41774 -1;46046 -1;42291 -1;43198 -1;46515 -1;46966 -1;42301 -1;46529 -1;43233 -1;46995 -1;47340 -1;47440 -1;47460 -1;47572 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14933 B17088.80;26390 B17088.81;30153 B17088.82;30168 B17088.83;36350 B17088.84;33762 B17088.85;36521 B17088.86;41422 B17088.87;42674 B17088.88;33775 B17088.89;41409 B17088.149;36544 B17088.91;42691 B17088.92;45270 B17088.93;45963 B17088.94;45976 B17088.95;46789 B17088.96;37454 B17088.97;41734 B17088.98;41774 B17088.99;46046 B17088.100;42291 B17088.101;43198 B17088.102;46515 B17088.103;46966 B17088.104;42301 B17088.147;46529 B17088.150;43233 B17088.107;46995 B17088.108;47340 B17088.109;47440 B17088.110;47460 B17088.111;47572 B17088.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14927 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-801761) 67108864, degreeTerms% "14927 1;14932 -1;27121 -1;30153 -1;33985 -1;36350 -1;34197 -1;36521 -1;41979 -1;42674 -1;39047 -1;41409 -1;42010 -1;42691 -1;45460 -1;45963 -1;46578 -1;46789 -1;39346 -1;41734 -1;45357 -1;46046 -1;42561 -1;43198 -1;46663 -1;46966 -1;46226 -1;46529 -1;46742 -1;46995 -1;47368 -1;47440 -1;47517 -1;47572 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14932 B17088.80;27121 B17088.113;30153 B17088.82;33985 B17088.114;36350 B17088.84;34197 B17088.115;36521 B17088.86;41979 B17088.116;42674 B17088.88;39047 B17088.117;41409 B17088.149;42010 B17088.155;42691 B17088.92;45460 B17088.119;45963 B17088.94;46578 B17088.156;46789 B17088.96;39346 B17088.121;41734 B17088.98;45357 B17088.122;46046 B17088.100;42561 B17088.123;43198 B17088.102;46663 B17088.124;46966 B17088.104;46226 B17088.157;46529 B17088.150;46742 B17088.126;46995 B17088.108;47368 B17088.158;47440 B17088.110;47517 B17088.128;47572 B17088.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14927 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-740505) 67108864, degreeTerms% "14927 1;14931 -1;27173 -1;30168 -1;33985 -1;36350 -1;39112 -1;41422 -1;41979 -1;42674 -1;34279 -1;36544 -1;42010 -1;42691 -1;45521 -1;45976 -1;46578 -1;46789 -1;39411 -1;41774 -1;45357 -1;46046 -1;46230 -1;46515 -1;46663 -1;46966 -1;42657 -1;43233 -1;46742 -1;46995 -1;47400 -1;47460 -1;47517 -1;47572 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14931 B17088.80;27173 B17088.129;30168 B17088.83;33985 B17088.114;36350 B17088.84;39112 B17088.130;41422 B17088.87;41979 B17088.116;42674 B17088.88;34279 B17088.131;36544 B17088.91;42010 B17088.155;42691 B17088.92;45521 B17088.132;45976 B17088.95;46578 B17088.156;46789 B17088.96;39411 B17088.133;41774 B17088.99;45357 B17088.122;46046 B17088.100;46230 B17088.134;46515 B17088.103;46663 B17088.124;46966 B17088.104;42657 B17088.135;43233 B17088.107;46742 B17088.126;46995 B17088.108;47400 B17088.136;47460 B17088.111;47517 B17088.128;47572 B17088.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14927 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-481243) 33554432, degreeTerms% "14927 1;14930 -1;31064 -1;33762 -1;34197 -1;36521 -1;39112 -1;41422 -1;41979 -1;42674 -1;44220 -1;45270 -1;45460 -1;45963 -1;45521 -1;45976 -1;46578 -1;46789 -1;40062 -1;42291 -1;42561 -1;43198 -1;46230 -1;46515 -1;46663 -1;46966 -1;46619 -1;47340 -1;47368 -1;47440 -1;47400 -1;47460 -1;47517 -1;47572 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14930 B17088.80;31064 B17088.137;33762 B17088.85;34197 B17088.115;36521 B17088.86;39112 B17088.130;41422 B17088.87;41979 B17088.116;42674 B17088.88;44220 B17088.138;45270 B17088.93;45460 B17088.119;45963 B17088.94;45521 B17088.132;45976 B17088.95;46578 B17088.156;46789 B17088.96;40062 B17088.139;42291 B17088.101;42561 B17088.123;43198 B17088.102;46230 B17088.134;46515 B17088.103;46663 B17088.124;46966 B17088.104;46619 B17088.140;47340 B17088.109;47368 B17088.158;47440 B17088.110;47400 B17088.136;47460 B17088.111;47517 B17088.128;47572 B17088.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14927 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-296433) 33554432, degreeTerms% "14927 1;14929 -1;31073 -1;33775 -1;39047 -1;41409 -1;34279 -1;36544 -1;42010 -1;42691 -1;44220 -1;45270 -1;45460 -1;45963 -1;45521 -1;45976 -1;46578 -1;46789 -1;40070 -1;42301 -1;46226 -1;46529 -1;42657 -1;43233 -1;46742 -1;46995 -1;46619 -1;47340 -1;47368 -1;47440 -1;47400 -1;47460 -1;47517 -1;47572 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14929 B17088.80;31073 B17088.141;33775 B17088.89;39047 B17088.117;41409 B17088.149;34279 B17088.131;36544 B17088.91;42010 B17088.155;42691 B17088.92;44220 B17088.138;45270 B17088.93;45460 B17088.119;45963 B17088.94;45521 B17088.132;45976 B17088.95;46578 B17088.156;46789 B17088.96;40070 B17088.142;42301 B17088.147;46226 B17088.157;46529 B17088.150;42657 B17088.135;43233 B17088.107;46742 B17088.126;46995 B17088.108;46619 B17088.140;47340 B17088.109;47368 B17088.158;47440 B17088.110;47400 B17088.136;47460 B17088.111;47517 B17088.128;47572 B17088.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14927 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-876055) 67108864, degreeTerms% "14927 1;14928 -1;36828 -1;37454 -1;39346 -1;41734 -1;39411 -1;41774 -1;45357 -1;46046 -1;40062 -1;42291 -1;42561 -1;43198 -1;46230 -1;46515 -1;46663 -1;46966 -1;40070 -1;42301 -1;46226 -1;46529 -1;42657 -1;43233 -1;46742 -1;46995 -1;46619 -1;47340 -1;47368 -1;47440 -1;47400 -1;47460 -1;47517 -1;47572 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14928 B17088.80;36828 B17088.143;37454 B17088.97;39346 B17088.121;41734 B17088.98;39411 B17088.133;41774 B17088.99;45357 B17088.122;46046 B17088.100;40062 B17088.139;42291 B17088.101;42561 B17088.123;43198 B17088.102;46230 B17088.134;46515 B17088.103;46663 B17088.124;46966 B17088.104;40070 B17088.142;42301 B17088.147;46226 B17088.157;46529 B17088.150;42657 B17088.135;43233 B17088.107;46742 B17088.126;46995 B17088.108;46619 B17088.140;47340 B17088.109;47368 B17088.158;47440 B17088.110;47400 B17088.136;47460 B17088.111;47517 B17088.128;47572 B17088.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14934 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-7263) 524288, degreeTerms% "14934 1;14940 -1;26391 -1;30155 -1;30164 -1;36351 -1;33758 -1;36523 -1;41418 -1;42675 -1;33774 -1;41410 -1;36541 -1;42687 -1;45271 -1;45964 -1;45973 -1;46791 -1;37459 -1;41740 -1;41772 -1;46048 -1;42288 -1;43201 -1;46517 -1;46968 -1;42302 -1;46528 -1;43229 -1;46990 -1;47343 -1;47445 -1;47457 -1;47573 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14940 B17088.80;26391 B17088.81;30155 B17088.82;30164 B17088.83;36351 B17088.84;33758 B17088.85;36523 B17088.86;41418 B17088.87;42675 B17088.88;33774 B17088.89;41410 B17088.90;36541 B17088.91;42687 B17088.92;45271 B17088.93;45964 B17088.94;45973 B17088.95;46791 B17088.96;37459 B17088.97;41740 B17088.98;41772 B17088.99;46048 B17088.100;42288 B17088.101;43201 B17088.102;46517 B17088.103;46968 B17088.104;42302 B17088.105;46528 B17088.106;43229 B17088.107;46990 B17088.108;47343 B17088.109;47445 B17088.110;47457 B17088.111;47573 B17088.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14934 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-459527) 67108864, degreeTerms% "14934 1;14939 -1;27127 -1;30155 -1;33988 -1;36351 -1;34201 -1;36523 -1;41984 -1;42675 -1;39055 -1;41410 -1;41992 -1;42687 -1;45465 -1;45964 -1;46579 -1;46791 -1;39368 -1;41740 -1;45373 -1;46048 -1;42566 -1;43201 -1;46669 -1;46968 -1;46239 -1;46528 -1;46716 -1;46990 -1;47372 -1;47445 -1;47518 -1;47573 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14939 B17088.80;27127 B17088.113;30155 B17088.82;33988 B17088.114;36351 B17088.84;34201 B17088.115;36523 B17088.86;41984 B17088.116;42675 B17088.88;39055 B17088.117;41410 B17088.90;41992 B17088.155;42687 B17088.92;45465 B17088.119;45964 B17088.94;46579 B17088.156;46791 B17088.96;39368 B17088.121;41740 B17088.98;45373 B17088.122;46048 B17088.100;42566 B17088.123;43201 B17088.102;46669 B17088.124;46968 B17088.104;46239 B17088.125;46528 B17088.106;46716 B17088.126;46990 B17088.108;47372 B17088.158;47445 B17088.110;47518 B17088.128;47573 B17088.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14934 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-874997) 33554432, degreeTerms% "14934 1;14938 -1;27144 -1;30164 -1;33988 -1;36351 -1;39040 -1;41418 -1;41984 -1;42675 -1;34237 -1;36541 -1;41992 -1;42687 -1;45486 -1;45973 -1;46579 -1;46791 -1;39387 -1;41772 -1;45373 -1;46048 -1;46210 -1;46517 -1;46669 -1;46968 -1;42616 -1;43229 -1;46716 -1;46990 -1;47394 -1;47457 -1;47518 -1;47573 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14938 B17088.80;27144 B17088.129;30164 B17088.83;33988 B17088.114;36351 B17088.84;39040 B17088.130;41418 B17088.87;41984 B17088.116;42675 B17088.88;34237 B17088.131;36541 B17088.91;41992 B17088.155;42687 B17088.92;45486 B17088.132;45973 B17088.95;46579 B17088.156;46791 B17088.96;39387 B17088.133;41772 B17088.99;45373 B17088.122;46048 B17088.100;46210 B17088.159;46517 B17088.103;46669 B17088.124;46968 B17088.104;42616 B17088.135;43229 B17088.107;46716 B17088.126;46990 B17088.108;47394 B17088.136;47457 B17088.111;47518 B17088.128;47573 B17088.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14934 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-625455) 67108864, degreeTerms% "14934 1;14937 -1;31032 -1;33758 -1;34201 -1;36523 -1;39040 -1;41418 -1;41984 -1;42675 -1;44202 -1;45271 -1;45465 -1;45964 -1;45486 -1;45973 -1;46579 -1;46791 -1;40024 -1;42288 -1;42566 -1;43201 -1;46210 -1;46517 -1;46669 -1;46968 -1;46648 -1;47343 -1;47372 -1;47445 -1;47394 -1;47457 -1;47518 -1;47573 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14937 B17088.80;31032 B17088.137;33758 B17088.85;34201 B17088.115;36523 B17088.86;39040 B17088.130;41418 B17088.87;41984 B17088.116;42675 B17088.88;44202 B17088.138;45271 B17088.93;45465 B17088.119;45964 B17088.94;45486 B17088.132;45973 B17088.95;46579 B17088.156;46791 B17088.96;40024 B17088.139;42288 B17088.101;42566 B17088.123;43201 B17088.102;46210 B17088.159;46517 B17088.103;46669 B17088.124;46968 B17088.104;46648 B17088.140;47343 B17088.109;47372 B17088.158;47445 B17088.110;47394 B17088.136;47457 B17088.111;47518 B17088.128;47573 B17088.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14934 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-6913) 262144, degreeTerms% "14934 1;14936 -1;31072 -1;33774 -1;39055 -1;41410 -1;34237 -1;36541 -1;41992 -1;42687 -1;44202 -1;45271 -1;45465 -1;45964 -1;45486 -1;45973 -1;46579 -1;46791 -1;40088 -1;42302 -1;46239 -1;46528 -1;42616 -1;43229 -1;46716 -1;46990 -1;46648 -1;47343 -1;47372 -1;47445 -1;47394 -1;47457 -1;47518 -1;47573 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14936 B17088.80;31072 B17088.141;33774 B17088.89;39055 B17088.117;41410 B17088.90;34237 B17088.131;36541 B17088.91;41992 B17088.155;42687 B17088.92;44202 B17088.138;45271 B17088.93;45465 B17088.119;45964 B17088.94;45486 B17088.132;45973 B17088.95;46579 B17088.156;46791 B17088.96;40088 B17088.142;42302 B17088.105;46239 B17088.125;46528 B17088.106;42616 B17088.135;43229 B17088.107;46716 B17088.126;46990 B17088.108;46648 B17088.140;47343 B17088.109;47372 B17088.158;47445 B17088.110;47394 B17088.136;47457 B17088.111;47518 B17088.128;47573 B17088.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14934 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-919357) 33554432, degreeTerms% "14934 1;14935 -1;36848 -1;37459 -1;39368 -1;41740 -1;39387 -1;41772 -1;45373 -1;46048 -1;40024 -1;42288 -1;42566 -1;43201 -1;46210 -1;46517 -1;46669 -1;46968 -1;40088 -1;42302 -1;46239 -1;46528 -1;42616 -1;43229 -1;46716 -1;46990 -1;46648 -1;47343 -1;47372 -1;47445 -1;47394 -1;47457 -1;47518 -1;47573 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14935 B17088.80;36848 B17088.143;37459 B17088.97;39368 B17088.121;41740 B17088.98;39387 B17088.133;41772 B17088.99;45373 B17088.122;46048 B17088.100;40024 B17088.139;42288 B17088.101;42566 B17088.123;43201 B17088.102;46210 B17088.159;46517 B17088.103;46669 B17088.124;46968 B17088.104;40088 B17088.142;42302 B17088.105;46239 B17088.125;46528 B17088.106;42616 B17088.135;43229 B17088.107;46716 B17088.126;46990 B17088.108;46648 B17088.140;47343 B17088.109;47372 B17088.158;47445 B17088.110;47394 B17088.136;47457 B17088.111;47518 B17088.128;47573 B17088.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14941 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-95605) 8388608, degreeTerms% "14941 1;14947 -1;26392 -1;30156 -1;30165 -1;36352 -1;33764 -1;36525 -1;41420 -1;42677 -1;33773 -1;41411 -1;36540 -1;42688 -1;45272 -1;45965 -1;45974 -1;46792 -1;37455 -1;41738 -1;41770 -1;46050 -1;42294 -1;43203 -1;46521 -1;46971 -1;42300 -1;46527 -1;43226 -1;46989 -1;47345 -1;47447 -1;47458 -1;47574 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14947 B17088.80;26392 B17088.81;30156 B17088.82;30165 B17088.83;36352 B17088.84;33764 B17088.85;36525 B17088.86;41420 B17088.87;42677 B17088.88;33773 B17088.89;41411 B17088.90;36540 B17088.91;42688 B17088.92;45272 B17088.93;45965 B17088.94;45974 B17088.95;46792 B17088.96;37455 B17088.97;41738 B17088.98;41770 B17088.99;46050 B17088.100;42294 B17088.101;43203 B17088.102;46521 B17088.103;46971 B17088.104;42300 B17088.105;46527 B17088.106;43226 B17088.107;46989 B17088.108;47345 B17088.109;47447 B17088.110;47458 B17088.111;47574 B17088.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14941 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-985803) 67108864, degreeTerms% "14941 1;14946 -1;27128 -1;30156 -1;33989 -1;36352 -1;34207 -1;36525 -1;41986 -1;42677 -1;39056 -1;41411 -1;42002 -1;42688 -1;45466 -1;45965 -1;46580 -1;46792 -1;39363 -1;41738 -1;45361 -1;46050 -1;42572 -1;43203 -1;46673 -1;46971 -1;46238 -1;46527 -1;46705 -1;46989 -1;47374 -1;47447 -1;47519 -1;47574 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14946 B17088.80;27128 B17088.113;30156 B17088.82;33989 B17088.114;36352 B17088.84;34207 B17088.115;36525 B17088.86;41986 B17088.116;42677 B17088.88;39056 B17088.117;41411 B17088.90;42002 B17088.118;42688 B17088.92;45466 B17088.119;45965 B17088.94;46580 B17088.120;46792 B17088.96;39363 B17088.121;41738 B17088.98;45361 B17088.160;46050 B17088.100;42572 B17088.123;43203 B17088.102;46673 B17088.124;46971 B17088.104;46238 B17088.125;46527 B17088.106;46705 B17088.126;46989 B17088.108;47374 B17088.127;47447 B17088.110;47519 B17088.128;47574 B17088.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17168
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17184

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14941 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-12719) 1048576, degreeTerms% "14941 1;14945 -1;27153 -1;30165 -1;33989 -1;36352 -1;39073 -1;41420 -1;41986 -1;42677 -1;34227 -1;36540 -1;42002 -1;42688 -1;45507 -1;45974 -1;46580 -1;46792 -1;39354 -1;41770 -1;45361 -1;46050 -1;46232 -1;46521 -1;46673 -1;46971 -1;42583 -1;43226 -1;46705 -1;46989 -1;47393 -1;47458 -1;47519 -1;47574 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14945 B17088.80;27153 B17088.129;30165 B17088.83;33989 B17088.114;36352 B17088.84;39073 B17088.130;41420 B17088.87;41986 B17088.116;42677 B17088.88;34227 B17088.131;36540 B17088.91;42002 B17088.118;42688 B17088.92;45507 B17088.132;45974 B17088.95;46580 B17088.120;46792 B17088.96;39354 B17088.133;41770 B17088.99;45361 B17088.160;46050 B17088.100;46232 B17088.134;46521 B17088.103;46673 B17088.124;46971 B17088.104;42583 B17088.135;43226 B17088.107;46705 B17088.126;46989 B17088.108;47393 B17088.136;47458 B17088.111;47519 B17088.128;47574 B17088.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14941 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-584565) 33554432, degreeTerms% "14941 1;14944 -1;31066 -1;33764 -1;34207 -1;36525 -1;39073 -1;41420 -1;41986 -1;42677 -1;44221 -1;45272 -1;45466 -1;45965 -1;45507 -1;45974 -1;46580 -1;46792 -1;40069 -1;42294 -1;42572 -1;43203 -1;46232 -1;46521 -1;46673 -1;46971 -1;46620 -1;47345 -1;47374 -1;47447 -1;47393 -1;47458 -1;47519 -1;47574 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14944 B17088.80;31066 B17088.137;33764 B17088.85;34207 B17088.115;36525 B17088.86;39073 B17088.130;41420 B17088.87;41986 B17088.116;42677 B17088.88;44221 B17088.138;45272 B17088.93;45466 B17088.119;45965 B17088.94;45507 B17088.132;45974 B17088.95;46580 B17088.120;46792 B17088.96;40069 B17088.139;42294 B17088.101;42572 B17088.123;43203 B17088.102;46232 B17088.134;46521 B17088.103;46673 B17088.124;46971 B17088.104;46620 B17088.153;47345 B17088.109;47374 B17088.127;47447 B17088.110;47393 B17088.136;47458 B17088.111;47519 B17088.128;47574 B17088.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14941 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-974891) 67108864, degreeTerms% "14941 1;14943 -1;31071 -1;33773 -1;39056 -1;41411 -1;34227 -1;36540 -1;42002 -1;42688 -1;44221 -1;45272 -1;45466 -1;45965 -1;45507 -1;45974 -1;46580 -1;46792 -1;40063 -1;42300 -1;46238 -1;46527 -1;42583 -1;43226 -1;46705 -1;46989 -1;46620 -1;47345 -1;47374 -1;47447 -1;47393 -1;47458 -1;47519 -1;47574 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14943 B17088.80;31071 B17088.141;33773 B17088.89;39056 B17088.117;41411 B17088.90;34227 B17088.131;36540 B17088.91;42002 B17088.118;42688 B17088.92;44221 B17088.138;45272 B17088.93;45466 B17088.119;45965 B17088.94;45507 B17088.132;45974 B17088.95;46580 B17088.120;46792 B17088.96;40063 B17088.142;42300 B17088.105;46238 B17088.125;46527 B17088.106;42583 B17088.135;43226 B17088.107;46705 B17088.126;46989 B17088.108;46620 B17088.153;47345 B17088.109;47374 B17088.127;47447 B17088.110;47393 B17088.136;47458 B17088.111;47519 B17088.128;47574 B17088.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14941 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-952655) 67108864, degreeTerms% "14941 1;14942 -1;36830 -1;37455 -1;39363 -1;41738 -1;39354 -1;41770 -1;45361 -1;46050 -1;40069 -1;42294 -1;42572 -1;43203 -1;46232 -1;46521 -1;46673 -1;46971 -1;40063 -1;42300 -1;46238 -1;46527 -1;42583 -1;43226 -1;46705 -1;46989 -1;46620 -1;47345 -1;47374 -1;47447 -1;47393 -1;47458 -1;47519 -1;47574 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14942 B17088.80;36830 B17088.161;37455 B17088.97;39363 B17088.121;41738 B17088.98;39354 B17088.133;41770 B17088.99;45361 B17088.160;46050 B17088.100;40069 B17088.139;42294 B17088.101;42572 B17088.123;43203 B17088.102;46232 B17088.134;46521 B17088.103;46673 B17088.124;46971 B17088.104;40063 B17088.142;42300 B17088.105;46238 B17088.125;46527 B17088.106;42583 B17088.135;43226 B17088.107;46705 B17088.126;46989 B17088.108;46620 B17088.153;47345 B17088.109;47374 B17088.127;47447 B17088.110;47393 B17088.136;47458 B17088.111;47519 B17088.128;47574 B17088.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14948 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-582691) 67108864, degreeTerms% "14948 1;14954 -1;26393 -1;30157 -1;30169 -1;36353 -1;33759 -1;36524 -1;41423 -1;42679 -1;33770 -1;41410 -1;36543 -1;42693 -1;45273 -1;45966 -1;45977 -1;46795 -1;37460 -1;41741 -1;41777 -1;46049 -1;42290 -1;43202 -1;46519 -1;46969 -1;42299 -1;46528 -1;43232 -1;46993 -1;47344 -1;47446 -1;47461 -1;47575 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14954 B17088.80;26393 B17088.81;30157 B17088.82;30169 B17088.83;36353 B17088.84;33759 B17088.85;36524 B17088.86;41423 B17088.87;42679 B17088.88;33770 B17088.89;41410 B17088.149;36543 B17088.91;42693 B17088.92;45273 B17088.93;45966 B17088.94;45977 B17088.95;46795 B17088.96;37460 B17088.97;41741 B17088.98;41777 B17088.99;46049 B17088.100;42290 B17088.101;43202 B17088.102;46519 B17088.103;46969 B17088.104;42299 B17088.147;46528 B17088.150;43232 B17088.107;46993 B17088.108;47344 B17088.109;47446 B17088.110;47461 B17088.111;47575 B17088.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14948 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-81045) 33554432, degreeTerms% "14948 1;14953 -1;27129 -1;30157 -1;33994 -1;36353 -1;34202 -1;36524 -1;41988 -1;42679 -1;39050 -1;41410 -1;42011 -1;42693 -1;45467 -1;45966 -1;46582 -1;46795 -1;39369 -1;41741 -1;45379 -1;46049 -1;42568 -1;43202 -1;46671 -1;46969 -1;46216 -1;46528 -1;46740 -1;46993 -1;47373 -1;47446 -1;47520 -1;47575 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14953 B17088.80;27129 B17088.113;30157 B17088.82;33994 B17088.114;36353 B17088.84;34202 B17088.115;36524 B17088.86;41988 B17088.116;42679 B17088.88;39050 B17088.117;41410 B17088.149;42011 B17088.155;42693 B17088.92;45467 B17088.119;45966 B17088.94;46582 B17088.156;46795 B17088.96;39369 B17088.121;41741 B17088.98;45379 B17088.122;46049 B17088.100;42568 B17088.123;43202 B17088.102;46671 B17088.124;46969 B17088.104;46216 B17088.157;46528 B17088.150;46740 B17088.126;46993 B17088.108;47373 B17088.158;47446 B17088.110;47520 B17088.128;47575 B17088.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14948 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1147521) 67108864, degreeTerms% "14948 1;14952 -1;27174 -1;30169 -1;33994 -1;36353 -1;39097 -1;41423 -1;41988 -1;42679 -1;34267 -1;36543 -1;42011 -1;42693 -1;45522 -1;45977 -1;46582 -1;46795 -1;39429 -1;41777 -1;45379 -1;46049 -1;46222 -1;46519 -1;46671 -1;46969 -1;42646 -1;43232 -1;46740 -1;46993 -1;47399 -1;47461 -1;47520 -1;47575 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14952 B17088.80;27174 B17088.129;30169 B17088.83;33994 B17088.114;36353 B17088.84;39097 B17088.130;41423 B17088.87;41988 B17088.116;42679 B17088.88;34267 B17088.131;36543 B17088.91;42011 B17088.155;42693 B17088.92;45522 B17088.132;45977 B17088.95;46582 B17088.156;46795 B17088.96;39429 B17088.133;41777 B17088.99;45379 B17088.122;46049 B17088.100;46222 B17088.159;46519 B17088.103;46671 B17088.124;46969 B17088.104;42646 B17088.135;43232 B17088.107;46740 B17088.126;46993 B17088.108;47399 B17088.136;47461 B17088.111;47520 B17088.128;47575 B17088.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14948 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-204457) 67108864, degreeTerms% "14948 1;14951 -1;31042 -1;33759 -1;34202 -1;36524 -1;39097 -1;41423 -1;41988 -1;42679 -1;44182 -1;45273 -1;45467 -1;45966 -1;45522 -1;45977 -1;46582 -1;46795 -1;40035 -1;42290 -1;42568 -1;43202 -1;46222 -1;46519 -1;46671 -1;46969 -1;46633 -1;47344 -1;47373 -1;47446 -1;47399 -1;47461 -1;47520 -1;47575 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14951 B17088.80;31042 B17088.137;33759 B17088.85;34202 B17088.115;36524 B17088.86;39097 B17088.130;41423 B17088.87;41988 B17088.116;42679 B17088.88;44182 B17088.138;45273 B17088.93;45467 B17088.119;45966 B17088.94;45522 B17088.132;45977 B17088.95;46582 B17088.156;46795 B17088.96;40035 B17088.139;42290 B17088.101;42568 B17088.123;43202 B17088.102;46222 B17088.159;46519 B17088.103;46671 B17088.124;46969 B17088.104;46633 B17088.140;47344 B17088.109;47373 B17088.158;47446 B17088.110;47399 B17088.136;47461 B17088.111;47520 B17088.128;47575 B17088.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14948 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-12057) 16777216, degreeTerms% "14948 1;14950 -1;31043 -1;33770 -1;39050 -1;41410 -1;34267 -1;36543 -1;42011 -1;42693 -1;44182 -1;45273 -1;45467 -1;45966 -1;45522 -1;45977 -1;46582 -1;46795 -1;40036 -1;42299 -1;46216 -1;46528 -1;42646 -1;43232 -1;46740 -1;46993 -1;46633 -1;47344 -1;47373 -1;47446 -1;47399 -1;47461 -1;47520 -1;47575 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14950 B17088.80;31043 B17088.141;33770 B17088.89;39050 B17088.117;41410 B17088.149;34267 B17088.131;36543 B17088.91;42011 B17088.155;42693 B17088.92;44182 B17088.138;45273 B17088.93;45467 B17088.119;45966 B17088.94;45522 B17088.132;45977 B17088.95;46582 B17088.156;46795 B17088.96;40036 B17088.142;42299 B17088.147;46216 B17088.157;46528 B17088.150;42646 B17088.135;43232 B17088.107;46740 B17088.126;46993 B17088.108;46633 B17088.140;47344 B17088.109;47373 B17088.158;47446 B17088.110;47399 B17088.136;47461 B17088.111;47520 B17088.128;47575 B17088.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 1), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14948 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1417) 8388608, degreeTerms% "14948 1;14949 -1;36849 -1;37460 -1;39369 -1;41741 -1;39429 -1;41777 -1;45379 -1;46049 -1;40035 -1;42290 -1;42568 -1;43202 -1;46222 -1;46519 -1;46671 -1;46969 -1;40036 -1;42299 -1;46216 -1;46528 -1;42646 -1;43232 -1;46740 -1;46993 -1;46633 -1;47344 -1;47373 -1;47446 -1;47399 -1;47461 -1;47520 -1;47575 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14949 B17088.80;36849 B17088.143;37460 B17088.97;39369 B17088.121;41741 B17088.98;39429 B17088.133;41777 B17088.99;45379 B17088.122;46049 B17088.100;40035 B17088.139;42290 B17088.101;42568 B17088.123;43202 B17088.102;46222 B17088.159;46519 B17088.103;46671 B17088.124;46969 B17088.104;40036 B17088.142;42299 B17088.147;46216 B17088.157;46528 B17088.150;42646 B17088.135;43232 B17088.107;46740 B17088.126;46993 B17088.108;46633 B17088.140;47344 B17088.109;47373 B17088.158;47446 B17088.110;47399 B17088.136;47461 B17088.111;47520 B17088.128;47575 B17088.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14955 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1102613) 67108864, degreeTerms% "14955 1;14961 -1;26394 -1;30170 -1;30181 -1;36354 -1;33740 -1;36526 -1;41412 -1;42694 -1;33786 -1;41425 -1;36553 -1;42719 -1;45262 -1;45979 -1;45989 -1;46805 -1;37461 -1;41755 -1;41778 -1;46052 -1;42274 -1;43204 -1;46508 -1;46972 -1;42303 -1;46543 -1;43235 -1;47006 -1;47336 -1;47448 -1;47462 -1;47576 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14961 B17088.80;26394 B17088.81;30170 B17088.82;30181 B17088.83;36354 B17088.84;33740 B17088.85;36526 B17088.86;41412 B17088.162;42694 B17088.88;33786 B17088.89;41425 B17088.90;36553 B17088.91;42719 B17088.92;45262 B17088.163;45979 B17088.94;45989 B17088.95;46805 B17088.96;37461 B17088.97;41755 B17088.98;41778 B17088.99;46052 B17088.100;42274 B17088.101;43204 B17088.102;46508 B17088.164;46972 B17088.104;42303 B17088.147;46543 B17088.106;43235 B17088.107;47006 B17088.108;47336 B17088.165;47448 B17088.110;47462 B17088.111;47576 B17088.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14955 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-257919) 16777216, degreeTerms% "14955 1;14960 -1;27175 -1;30170 -1;34019 -1;36354 -1;34250 -1;36526 -1;42012 -1;42694 -1;39113 -1;41425 -1;42020 -1;42719 -1;45525 -1;45979 -1;46583 -1;46805 -1;39421 -1;41755 -1;45403 -1;46052 -1;42620 -1;43204 -1;46725 -1;46972 -1;46247 -1;46543 -1;46752 -1;47006 -1;47375 -1;47448 -1;47521 -1;47576 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14960 B17088.80;27175 B17088.113;30170 B17088.82;34019 B17088.114;36354 B17088.84;34250 B17088.115;36526 B17088.86;42012 B17088.116;42694 B17088.88;39113 B17088.117;41425 B17088.90;42020 B17088.118;42719 B17088.92;45525 B17088.119;45979 B17088.94;46583 B17088.120;46805 B17088.96;39421 B17088.121;41755 B17088.98;45403 B17088.122;46052 B17088.100;42620 B17088.123;43204 B17088.102;46725 B17088.124;46972 B17088.104;46247 B17088.125;46543 B17088.106;46752 B17088.126;47006 B17088.108;47375 B17088.127;47448 B17088.110;47521 B17088.128;47576 B17088.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14955 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-113713) 8388608, degreeTerms% "14955 1;14959 -1;27181 -1;30181 -1;34019 -1;36354 -1;39087 -1;41412 -1;42012 -1;42694 -1;34283 -1;36553 -1;42020 -1;42719 -1;45533 -1;45989 -1;46583 -1;46805 -1;39430 -1;41778 -1;45403 -1;46052 -1;46199 -1;46508 -1;46725 -1;46972 -1;42659 -1;43235 -1;46752 -1;47006 -1;47411 -1;47462 -1;47521 -1;47576 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14959 B17088.80;27181 B17088.129;30181 B17088.83;34019 B17088.114;36354 B17088.84;39087 B17088.130;41412 B17088.162;42012 B17088.116;42694 B17088.88;34283 B17088.131;36553 B17088.91;42020 B17088.118;42719 B17088.92;45533 B17088.132;45989 B17088.95;46583 B17088.120;46805 B17088.96;39430 B17088.133;41778 B17088.99;45403 B17088.122;46052 B17088.100;46199 B17088.134;46508 B17088.164;46725 B17088.124;46972 B17088.104;42659 B17088.135;43235 B17088.107;46752 B17088.126;47006 B17088.108;47411 B17088.136;47462 B17088.111;47521 B17088.128;47576 B17088.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14955 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-21739) 4194304, degreeTerms% "14955 1;14958 -1;31017 -1;33740 -1;34250 -1;36526 -1;39087 -1;41412 -1;42012 -1;42694 -1;44186 -1;45262 -1;45525 -1;45979 -1;45533 -1;45989 -1;46583 -1;46805 -1;40004 -1;42274 -1;42620 -1;43204 -1;46199 -1;46508 -1;46725 -1;46972 -1;46635 -1;47336 -1;47375 -1;47448 -1;47411 -1;47462 -1;47521 -1;47576 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14958 B17088.80;31017 B17088.137;33740 B17088.85;34250 B17088.115;36526 B17088.86;39087 B17088.130;41412 B17088.162;42012 B17088.116;42694 B17088.88;44186 B17088.138;45262 B17088.163;45525 B17088.119;45979 B17088.94;45533 B17088.132;45989 B17088.95;46583 B17088.120;46805 B17088.96;40004 B17088.139;42274 B17088.101;42620 B17088.123;43204 B17088.102;46199 B17088.134;46508 B17088.164;46725 B17088.124;46972 B17088.104;46635 B17088.140;47336 B17088.165;47375 B17088.127;47448 B17088.110;47411 B17088.136;47462 B17088.111;47521 B17088.128;47576 B17088.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14955 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-387133) 33554432, degreeTerms% "14955 1;14957 -1;31080 -1;33786 -1;39113 -1;41425 -1;34283 -1;36553 -1;42020 -1;42719 -1;44186 -1;45262 -1;45525 -1;45979 -1;45533 -1;45989 -1;46583 -1;46805 -1;40089 -1;42303 -1;46247 -1;46543 -1;42659 -1;43235 -1;46752 -1;47006 -1;46635 -1;47336 -1;47375 -1;47448 -1;47411 -1;47462 -1;47521 -1;47576 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14957 B17088.80;31080 B17088.141;33786 B17088.89;39113 B17088.117;41425 B17088.90;34283 B17088.131;36553 B17088.91;42020 B17088.118;42719 B17088.92;44186 B17088.138;45262 B17088.163;45525 B17088.119;45979 B17088.94;45533 B17088.132;45989 B17088.95;46583 B17088.120;46805 B17088.96;40089 B17088.142;42303 B17088.147;46247 B17088.125;46543 B17088.106;42659 B17088.135;43235 B17088.107;46752 B17088.126;47006 B17088.108;46635 B17088.140;47336 B17088.165;47375 B17088.127;47448 B17088.110;47411 B17088.136;47462 B17088.111;47521 B17088.128;47576 B17088.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14955 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-306417) 33554432, degreeTerms% "14955 1;14956 -1;36850 -1;37461 -1;39421 -1;41755 -1;39430 -1;41778 -1;45403 -1;46052 -1;40004 -1;42274 -1;42620 -1;43204 -1;46199 -1;46508 -1;46725 -1;46972 -1;40089 -1;42303 -1;46247 -1;46543 -1;42659 -1;43235 -1;46752 -1;47006 -1;46635 -1;47336 -1;47375 -1;47448 -1;47411 -1;47462 -1;47521 -1;47576 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14956 B17088.80;36850 B17088.143;37461 B17088.97;39421 B17088.121;41755 B17088.98;39430 B17088.133;41778 B17088.99;45403 B17088.122;46052 B17088.100;40004 B17088.139;42274 B17088.101;42620 B17088.123;43204 B17088.102;46199 B17088.134;46508 B17088.164;46725 B17088.124;46972 B17088.104;40089 B17088.142;42303 B17088.147;46247 B17088.125;46543 B17088.106;42659 B17088.135;43235 B17088.107;46752 B17088.126;47006 B17088.108;46635 B17088.140;47336 B17088.165;47375 B17088.127;47448 B17088.110;47411 B17088.136;47462 B17088.111;47521 B17088.128;47576 B17088.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17184
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows17200

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14962 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1305725) 67108864, degreeTerms% "14962 1;14966 -1;26395 -1;30171 -2;36355 -1;33744 -2;36529 -2;41414 -2;42696 -2;45263 -1;45980 -2;46806 -1;37462 -1;41757 -2;46054 -1;42277 -2;43207 -2;46513 -2;46975 -2;47338 -1;47451 -2;47577 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14966 B17088.80;26395 B17088.81;30171 B17088.82;30171 B17088.83;36355 B17088.84;33744 B17088.85;36529 B17088.86;41414 B17088.162;42696 B17088.88;33744 B17088.89;41414 B17088.149;36529 B17088.91;42696 B17088.92;45263 B17088.163;45980 B17088.94;45980 B17088.95;46806 B17088.96;37462 B17088.97;41757 B17088.98;41757 B17088.99;46054 B17088.100;42277 B17088.166;43207 B17088.102;46513 B17088.164;46975 B17088.104;42277 B17088.147;46513 B17088.150;43207 B17088.107;46975 B17088.108;47338 B17088.165;47451 B17088.110;47451 B17088.145;47577 B17088.112"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14962 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-509299) 67108864, degreeTerms% "14962 1;14965 -1;27176 -1;30171 -1;34020 -1;36355 -1;34256 -1;36529 -1;42013 -2;42696 -2;39091 -1;41414 -1;45526 -1;45980 -1;46584 -1;46806 -1;39423 -1;41757 -1;45404 -1;46054 -1;42626 -1;43207 -1;46728 -2;46975 -2;46206 -1;46513 -1;47378 -1;47451 -1;47522 -1;47577 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14965 B17088.146;27176 B17088.113;30171 B17088.82;34020 B17088.114;36355 B17088.84;34256 B17088.115;36529 B17088.86;42013 B17088.116;42696 B17088.88;39091 B17088.117;41414 B17088.149;42013 B17088.118;42696 B17088.92;45526 B17088.119;45980 B17088.94;46584 B17088.120;46806 B17088.96;39423 B17088.121;41757 B17088.98;45404 B17088.122;46054 B17088.100;42626 B17088.123;43207 B17088.102;46728 B17088.124;46975 B17088.104;46206 B17088.125;46513 B17088.150;46728 B17088.126;46975 B17088.108;47378 B17088.127;47451 B17088.110;47522 B17088.128;47577 B17088.112"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14962 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-509299) 67108864, degreeTerms% "14962 1;14965 -1;27176 -1;30171 -1;34020 -1;36355 -1;39091 -1;41414 -1;42013 -2;42696 -2;34256 -1;36529 -1;45526 -1;45980 -1;46584 -1;46806 -1;39423 -1;41757 -1;45404 -1;46054 -1;46206 -1;46513 -1;46728 -2;46975 -2;42626 -1;43207 -1;47378 -1;47451 -1;47522 -1;47577 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14965 B17088.146;27176 B17088.113;30171 B17088.82;34020 B17088.114;36355 B17088.84;34256 B17088.115;36529 B17088.86;42013 B17088.116;42696 B17088.88;39091 B17088.117;41414 B17088.149;42013 B17088.118;42696 B17088.92;45526 B17088.119;45980 B17088.94;46584 B17088.120;46806 B17088.96;39423 B17088.121;41757 B17088.98;45404 B17088.122;46054 B17088.100;42626 B17088.123;43207 B17088.102;46728 B17088.124;46975 B17088.104;46206 B17088.125;46513 B17088.150;46728 B17088.126;46975 B17088.108;47378 B17088.127;47451 B17088.110;47522 B17088.128;47577 B17088.112"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14962 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-399969) 67108864, degreeTerms% "14962 1;14964 -1;31024 -1;33744 -1;34256 -1;36529 -1;39091 -1;41414 -1;42013 -1;42696 -1;44189 -1;45263 -1;45526 -2;45980 -2;46584 -1;46806 -1;40014 -1;42277 -1;42626 -1;43207 -1;46206 -1;46513 -1;46728 -1;46975 -1;46638 -1;47338 -1;47378 -2;47451 -2;47522 -1;47577 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14964 B17088.146;31024 B17088.137;33744 B17088.85;34256 B17088.115;36529 B17088.86;39091 B17088.130;41414 B17088.162;42013 B17088.116;42696 B17088.88;44189 B17088.138;45263 B17088.163;45526 B17088.119;45980 B17088.94;45526 B17088.132;45980 B17088.95;46584 B17088.120;46806 B17088.96;40014 B17088.139;42277 B17088.166;42626 B17088.123;43207 B17088.102;46206 B17088.134;46513 B17088.164;46728 B17088.124;46975 B17088.104;46638 B17088.140;47338 B17088.165;47378 B17088.127;47451 B17088.110;47378 B17088.136;47451 B17088.145;47522 B17088.128;47577 B17088.112"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14962 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-399969) 67108864, degreeTerms% "14962 1;14964 -1;31024 -1;33744 -1;39091 -1;41414 -1;34256 -1;36529 -1;42013 -1;42696 -1;44189 -1;45263 -1;45526 -2;45980 -2;46584 -1;46806 -1;40014 -1;42277 -1;46206 -1;46513 -1;42626 -1;43207 -1;46728 -1;46975 -1;46638 -1;47338 -1;47378 -2;47451 -2;47522 -1;47577 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14964 B17088.146;31024 B17088.137;33744 B17088.85;34256 B17088.115;36529 B17088.86;39091 B17088.130;41414 B17088.162;42013 B17088.116;42696 B17088.88;44189 B17088.138;45263 B17088.163;45526 B17088.119;45980 B17088.94;45526 B17088.132;45980 B17088.95;46584 B17088.120;46806 B17088.96;40014 B17088.139;42277 B17088.166;42626 B17088.123;43207 B17088.102;46206 B17088.134;46513 B17088.164;46728 B17088.124;46975 B17088.104;46638 B17088.140;47338 B17088.165;47378 B17088.127;47451 B17088.110;47378 B17088.136;47451 B17088.145;47522 B17088.128;47577 B17088.112"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14962 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-308695) 33554432, degreeTerms% "14962 1;14963 -1;36851 -1;37462 -1;39423 -2;41757 -2;45404 -1;46054 -1;40014 -2;42277 -2;42626 -2;43207 -2;46206 -2;46513 -2;46728 -2;46975 -2;46638 -1;47338 -1;47378 -2;47451 -2;47522 -1;47577 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14963 B17088.80;36851 B17088.143;37462 B17088.97;39423 B17088.121;41757 B17088.98;39423 B17088.133;41757 B17088.99;45404 B17088.122;46054 B17088.100;40014 B17088.139;42277 B17088.166;42626 B17088.123;43207 B17088.102;46206 B17088.134;46513 B17088.164;46728 B17088.124;46975 B17088.104;40014 B17088.142;42277 B17088.147;46206 B17088.125;46513 B17088.150;42626 B17088.135;43207 B17088.107;46728 B17088.126;46975 B17088.108;46638 B17088.140;47338 B17088.165;47378 B17088.127;47451 B17088.110;47378 B17088.136;47451 B17088.145;47522 B17088.128;47577 B17088.112"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14967 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-410511) 33554432, degreeTerms% "14967 1;14973 -1;26396 -1;30172 -1;30182 -1;36356 -1;33743 -1;36528 -1;41415 -1;42697 -1;33777 -1;41426 -1;36546 -1;42720 -1;45266 -1;45981 -1;45991 -1;46807 -1;37442 -1;41743 -1;41745 -1;46053 -1;42275 -1;43205 -1;46511 -1;46974 -1;42286 -1;46533 -1;43216 -1;46998 -1;47337 -1;47450 -1;47463 -1;47578 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14973 B17088.80;26396 B17088.81;30172 B17088.82;30182 B17088.83;36356 B17088.84;33743 B17088.85;36528 B17088.86;41415 B17088.162;42697 B17088.88;33777 B17088.89;41426 B17088.149;36546 B17088.91;42720 B17088.92;45266 B17088.163;45981 B17088.94;45991 B17088.95;46807 B17088.96;37442 B17088.97;41743 B17088.98;41745 B17088.99;46053 B17088.100;42275 B17088.166;43205 B17088.102;46511 B17088.164;46974 B17088.104;42286 B17088.147;46533 B17088.150;43216 B17088.107;46998 B17088.108;47337 B17088.154;47450 B17088.110;47463 B17088.145;47578 B17088.112"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14967 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1018711) 67108864, degreeTerms% "14967 1;14972 -1;27177 -1;30172 -1;34021 -1;36356 -1;34255 -1;36528 -1;42014 -1;42697 -1;39114 -1;41426 -1;42021 -1;42720 -1;45527 -1;45981 -1;46585 -1;46807 -1;39403 -1;41743 -1;45398 -1;46053 -1;42624 -1;43205 -1;46727 -1;46974 -1;46241 -1;46533 -1;46745 -1;46998 -1;47377 -1;47450 -1;47523 -1;47578 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14972 B17088.80;27177 B17088.113;30172 B17088.82;34021 B17088.114;36356 B17088.84;34255 B17088.115;36528 B17088.86;42014 B17088.116;42697 B17088.88;39114 B17088.117;41426 B17088.149;42021 B17088.118;42720 B17088.92;45527 B17088.119;45981 B17088.94;46585 B17088.120;46807 B17088.96;39403 B17088.121;41743 B17088.98;45398 B17088.122;46053 B17088.100;42624 B17088.123;43205 B17088.102;46727 B17088.124;46974 B17088.104;46241 B17088.125;46533 B17088.150;46745 B17088.126;46998 B17088.108;47377 B17088.127;47450 B17088.110;47523 B17088.128;47578 B17088.112"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14967 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-243767) 16777216, degreeTerms% "14967 1;14971 -1;27182 -1;30182 -1;34021 -1;36356 -1;39092 -1;41415 -1;42014 -1;42697 -1;34281 -1;36546 -1;42021 -1;42720 -1;45534 -1;45991 -1;46585 -1;46807 -1;39405 -1;41745 -1;45398 -1;46053 -1;46205 -1;46511 -1;46727 -1;46974 -1;42652 -1;43216 -1;46745 -1;46998 -1;47402 -1;47463 -1;47523 -1;47578 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14971 B17088.80;27182 B17088.129;30182 B17088.83;34021 B17088.114;36356 B17088.84;39092 B17088.130;41415 B17088.162;42014 B17088.116;42697 B17088.88;34281 B17088.131;36546 B17088.91;42021 B17088.118;42720 B17088.92;45534 B17088.132;45991 B17088.95;46585 B17088.120;46807 B17088.96;39405 B17088.133;41745 B17088.99;45398 B17088.122;46053 B17088.100;46205 B17088.134;46511 B17088.164;46727 B17088.124;46974 B17088.104;42652 B17088.135;43216 B17088.107;46745 B17088.126;46998 B17088.108;47402 B17088.136;47463 B17088.145;47523 B17088.128;47578 B17088.112"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14967 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-521237) 33554432, degreeTerms% "14967 1;14970 -1;31023 -1;33743 -1;34255 -1;36528 -1;39092 -1;41415 -1;42014 -1;42697 -1;44194 -1;45266 -1;45527 -1;45981 -1;45534 -1;45991 -1;46585 -1;46807 -1;40008 -1;42275 -1;42624 -1;43205 -1;46205 -1;46511 -1;46727 -1;46974 -1;46604 -1;47337 -1;47377 -1;47450 -1;47402 -1;47463 -1;47523 -1;47578 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14970 B17088.80;31023 B17088.137;33743 B17088.85;34255 B17088.115;36528 B17088.86;39092 B17088.130;41415 B17088.162;42014 B17088.116;42697 B17088.88;44194 B17088.138;45266 B17088.163;45527 B17088.119;45981 B17088.94;45534 B17088.132;45991 B17088.95;46585 B17088.120;46807 B17088.96;40008 B17088.139;42275 B17088.166;42624 B17088.123;43205 B17088.102;46205 B17088.134;46511 B17088.164;46727 B17088.124;46974 B17088.104;46604 B17088.140;47337 B17088.154;47377 B17088.127;47450 B17088.110;47402 B17088.136;47463 B17088.145;47523 B17088.128;47578 B17088.112"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14967 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-815065) 67108864, degreeTerms% "14967 1;14969 -1;31075 -1;33777 -1;39114 -1;41426 -1;34281 -1;36546 -1;42021 -1;42720 -1;44194 -1;45266 -1;45527 -1;45981 -1;45534 -1;45991 -1;46585 -1;46807 -1;40056 -1;42286 -1;46241 -1;46533 -1;42652 -1;43216 -1;46745 -1;46998 -1;46604 -1;47337 -1;47377 -1;47450 -1;47402 -1;47463 -1;47523 -1;47578 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14969 B17088.80;31075 B17088.141;33777 B17088.89;39114 B17088.117;41426 B17088.149;34281 B17088.131;36546 B17088.91;42021 B17088.118;42720 B17088.92;44194 B17088.138;45266 B17088.163;45527 B17088.119;45981 B17088.94;45534 B17088.132;45991 B17088.95;46585 B17088.120;46807 B17088.96;40056 B17088.142;42286 B17088.147;46241 B17088.125;46533 B17088.150;42652 B17088.135;43216 B17088.107;46745 B17088.126;46998 B17088.108;46604 B17088.140;47337 B17088.154;47377 B17088.127;47450 B17088.110;47402 B17088.136;47463 B17088.145;47523 B17088.128;47578 B17088.112"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14967 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-237675) 16777216, degreeTerms% "14967 1;14968 -1;36821 -1;37442 -1;39403 -1;41743 -1;39405 -1;41745 -1;45398 -1;46053 -1;40008 -1;42275 -1;42624 -1;43205 -1;46205 -1;46511 -1;46727 -1;46974 -1;40056 -1;42286 -1;46241 -1;46533 -1;42652 -1;43216 -1;46745 -1;46998 -1;46604 -1;47337 -1;47377 -1;47450 -1;47402 -1;47463 -1;47523 -1;47578 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14968 B17088.80;36821 B17088.143;37442 B17088.97;39403 B17088.121;41743 B17088.98;39405 B17088.133;41745 B17088.99;45398 B17088.122;46053 B17088.100;40008 B17088.139;42275 B17088.166;42624 B17088.123;43205 B17088.102;46205 B17088.134;46511 B17088.164;46727 B17088.124;46974 B17088.104;40056 B17088.142;42286 B17088.147;46241 B17088.125;46533 B17088.150;42652 B17088.135;43216 B17088.107;46745 B17088.126;46998 B17088.108;46604 B17088.140;47337 B17088.154;47377 B17088.127;47450 B17088.110;47402 B17088.136;47463 B17088.145;47523 B17088.128;47578 B17088.112"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14974 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-285771) 33554432, degreeTerms% "14974 1;14980 -1;26398 -1;30174 -1;30184 -1;36357 -1;33749 -1;36530 -1;41418 -1;42698 -1;33791 -1;41427 -1;36555 -1;42721 -1;45273 -1;45982 -1;45992 -1;46808 -1;37467 -1;41760 -1;41781 -1;46055 -1;42281 -1;43209 -1;46517 -1;46976 -1;42311 -1;46544 -1;43237 -1;47007 -1;47344 -1;47453 -1;47468 -1;47582 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14980 B17088.80;26398 B17088.81;30174 B17088.82;30184 B17088.83;36357 B17088.84;33749 B17088.85;36530 B17088.86;41418 B17088.162;42698 B17088.88;33791 B17088.89;41427 B17088.90;36555 B17088.91;42721 B17088.92;45273 B17088.163;45982 B17088.94;45992 B17088.95;46808 B17088.96;37467 B17088.97;41760 B17088.98;41781 B17088.99;46055 B17088.100;42281 B17088.101;43209 B17088.102;46517 B17088.164;46976 B17088.104;42311 B17088.147;46544 B17088.106;43237 B17088.107;47007 B17088.108;47344 B17088.148;47453 B17088.110;47468 B17088.111;47582 B17088.112"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14974 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-827593) 67108864, degreeTerms% "14974 1;14979 -1;27135 -1;30174 -1;33980 -1;36357 -1;34212 -1;36530 -1;41984 -1;42698 -1;39064 -1;41427 -1;41985 -1;42721 -1;45475 -1;45982 -1;46579 -1;46808 -1;39376 -1;41760 -1;45354 -1;46055 -1;42590 -1;43209 -1;46679 -1;46976 -1;46245 -1;46544 -1;46682 -1;47007 -1;47380 -1;47453 -1;47527 -1;47582 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14979 B17088.80;27135 B17088.113;30174 B17088.82;33980 B17088.114;36357 B17088.84;34212 B17088.115;36530 B17088.86;41984 B17088.167;42698 B17088.88;39064 B17088.117;41427 B17088.90;41985 B17088.155;42721 B17088.92;45475 B17088.119;45982 B17088.94;46579 B17088.168;46808 B17088.96;39376 B17088.121;41760 B17088.98;45354 B17088.122;46055 B17088.100;42590 B17088.123;43209 B17088.102;46679 B17088.124;46976 B17088.104;46245 B17088.157;46544 B17088.106;46682 B17088.126;47007 B17088.108;47380 B17088.127;47453 B17088.110;47527 B17088.128;47582 B17088.112"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14974 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-230689) 67108864, degreeTerms% "14974 1;14978 -1;27136 -1;30184 -1;33980 -1;36357 -1;39060 -1;41418 -1;41984 -1;42698 -1;34218 -1;36555 -1;41985 -1;42721 -1;45476 -1;45992 -1;46579 -1;46808 -1;39378 -1;41781 -1;45354 -1;46055 -1;46207 -1;46517 -1;46679 -1;46976 -1;42596 -1;43237 -1;46682 -1;47007 -1;47404 -1;47468 -1;47527 -1;47582 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14978 B17088.80;27136 B17088.129;30184 B17088.83;33980 B17088.114;36357 B17088.84;39060 B17088.130;41418 B17088.162;41984 B17088.167;42698 B17088.88;34218 B17088.131;36555 B17088.91;41985 B17088.155;42721 B17088.92;45476 B17088.132;45992 B17088.95;46579 B17088.168;46808 B17088.96;39378 B17088.133;41781 B17088.99;45354 B17088.122;46055 B17088.100;46207 B17088.134;46517 B17088.164;46679 B17088.124;46976 B17088.104;42596 B17088.135;43237 B17088.107;46682 B17088.126;47007 B17088.108;47404 B17088.169;47468 B17088.111;47527 B17088.128;47582 B17088.112"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7103, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14974 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-656543) 67108864, degreeTerms% "14974 1;14977 -1;31025 -1;33749 -1;34212 -1;36530 -1;39060 -1;41418 -1;41984 -1;42698 -1;44195 -1;45273 -1;45475 -1;45982 -1;45476 -1;45992 -1;46579 -1;46808 -1;40015 -1;42281 -1;42590 -1;43209 -1;46207 -1;46517 -1;46679 -1;46976 -1;46643 -1;47344 -1;47380 -1;47453 -1;47404 -1;47468 -1;47527 -1;47582 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14977 B17088.80;31025 B17088.137;33749 B17088.85;34212 B17088.115;36530 B17088.86;39060 B17088.130;41418 B17088.162;41984 B17088.167;42698 B17088.88;44195 B17088.138;45273 B17088.163;45475 B17088.119;45982 B17088.94;45476 B17088.132;45992 B17088.95;46579 B17088.168;46808 B17088.96;40015 B17088.139;42281 B17088.101;42590 B17088.123;43209 B17088.102;46207 B17088.134;46517 B17088.164;46679 B17088.124;46976 B17088.104;46643 B17088.140;47344 B17088.148;47380 B17088.127;47453 B17088.110;47404 B17088.169;47468 B17088.111;47527 B17088.128;47582 B17088.112"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17200
end
