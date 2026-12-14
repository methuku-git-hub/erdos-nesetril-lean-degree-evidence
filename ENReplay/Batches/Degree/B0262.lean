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
public import EN.Certificate.ReplayDegreeMaskMoves.Rows16704
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P026
public import ENReplay.Keys.P041
public import ENReplay.Keys.P043
public import ENReplay.Keys.P051
public import ENReplay.Keys.P054
public import ENReplay.Keys.P058
public import ENReplay.Keys.P065
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P071
public import ENReplay.Keys.P073
public import ENReplay.Keys.P074
public import ENReplay.Keys.P076

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows16768

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14542 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-36835) 2097152, degreeTerms% "14542 1;14547 -1;24432 -1;25602 -1;33017 -1;35608 -1;33028 -2;35609 -2;41405 -2;41868 -2;45012 -1;45085 -1;45957 -1;46141 -1;33029 -1;35610 -1;45013 -1;45086 -1;41407 -2;41870 -2;45959 -2;46143 -2;45960 -1;46144 -1;47272 -1;47296 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14547 B16704.150;24432 B16704.101;25602 B16704.102;33017 B16704.103;35608 B16704.104;33028 B16704.105;35609 B16704.106;41405 B16704.107;41868 B16704.108;33028 B16704.109;35609 B16704.110;41405 B16704.111;41868 B16704.112;45012 B16704.113;45085 B16704.114;45957 B16704.115;46141 B16704.116;33029 B16704.117;35610 B16704.118;45013 B16704.119;45086 B16704.120;41407 B16704.121;41870 B16704.122;45959 B16704.123;46143 B16704.124;41407 B16704.125;41870 B16704.126;45959 B16704.127;46143 B16704.128;45960 B16704.129;46144 B16704.130;47272 B16704.131;47296 B16704.132"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14542 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-313025) 16777216, degreeTerms% "14542 1;14546 -1;24434 -1;25602 -1;33031 -1;35608 -1;33034 -2;35609 -2;41408 -2;41868 -2;45015 -1;45085 -1;45961 -1;46141 -1;33035 -1;35610 -1;45016 -1;45086 -1;41409 -2;41870 -2;45962 -2;46143 -2;45963 -1;46144 -1;47273 -1;47296 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14546 B16704.150;24434 B16704.151;25602 B16704.102;33031 B16704.135;35608 B16704.104;33034 B16704.152;35609 B16704.106;41408 B16704.137;41868 B16704.108;33034 B16704.153;35609 B16704.110;41408 B16704.139;41868 B16704.112;45015 B16704.154;45085 B16704.114;45961 B16704.141;46141 B16704.116;33035 B16704.155;35610 B16704.118;45016 B16704.143;45086 B16704.120;41409 B16704.156;41870 B16704.122;45962 B16704.145;46143 B16704.124;41409 B16704.157;41870 B16704.126;45962 B16704.147;46143 B16704.128;45963 B16704.158;46144 B16704.130;47273 B16704.149;47296 B16704.132"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14542 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-183869) 8388608, degreeTerms% "14542 1;14545 -1;30943 -1;33017 -1;33031 -1;35608 -1;39832 -2;41405 -2;41408 -2;41868 -2;45729 -1;45957 -1;45961 -1;46141 -1;44160 -1;45013 -1;45016 -1;45086 -1;45730 -2;45959 -2;45962 -2;46143 -2;47249 -1;47272 -1;47273 -1;47296 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14545 B16704.150;30943 B16704.134;33017 B16704.103;33031 B16704.135;35608 B16704.104;39832 B16704.136;41405 B16704.107;41408 B16704.137;41868 B16704.108;39832 B16704.138;41405 B16704.111;41408 B16704.139;41868 B16704.112;45729 B16704.140;45957 B16704.115;45961 B16704.141;46141 B16704.116;44160 B16704.142;45013 B16704.119;45016 B16704.143;45086 B16704.120;45730 B16704.144;45959 B16704.123;45962 B16704.145;46143 B16704.124;45730 B16704.146;45959 B16704.127;45962 B16704.147;46143 B16704.128;47249 B16704.148;47272 B16704.131;47273 B16704.149;47296 B16704.132"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14542 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-492211) 33554432, degreeTerms% "14542 1;14544 -1;30961 -1;33028 -1;33034 -1;35609 -1;39832 -1;41405 -1;41408 -1;41868 -1;44170 -1;45012 -1;45015 -1;45085 -1;45729 -1;45957 -1;45961 -1;46141 -1;39850 -1;41407 -1;41409 -1;41870 -1;45730 -1;45959 -1;45962 -1;46143 -1;45731 -1;45960 -1;45963 -1;46144 -1;47249 -1;47272 -1;47273 -1;47296 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14544 B16704.159;30961 B16704.160;33028 B16704.105;33034 B16704.152;35609 B16704.106;39832 B16704.136;41405 B16704.107;41408 B16704.137;41868 B16704.108;44170 B16704.161;45012 B16704.113;45015 B16704.154;45085 B16704.114;45729 B16704.140;45957 B16704.115;45961 B16704.141;46141 B16704.116;39850 B16704.162;41407 B16704.121;41409 B16704.156;41870 B16704.122;45730 B16704.144;45959 B16704.123;45962 B16704.145;46143 B16704.124;45731 B16704.163;45960 B16704.129;45963 B16704.158;46144 B16704.130;47249 B16704.148;47272 B16704.131;47273 B16704.149;47296 B16704.132"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-492211) 33554432, degreeTerms% "14542 1;14544 -1;30961 -1;33028 -1;33034 -1;35609 -1;39832 -1;41405 -1;41408 -1;41868 -1;44170 -1;45012 -1;45015 -1;45085 -1;45729 -1;45957 -1;45961 -1;46141 -1;39850 -1;41407 -1;41409 -1;41870 -1;45730 -1;45959 -1;45962 -1;46143 -1;45731 -1;45960 -1;45963 -1;46144 -1;47249 -1;47272 -1;47273 -1;47296 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14542 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1326145) 67108864, degreeTerms% "14542 1;14543 -1;30962 -1;33029 -1;33035 -1;35610 -1;44160 -1;45013 -1;45016 -1;45086 -1;39850 -2;41407 -2;41409 -2;41870 -2;45730 -2;45959 -2;45962 -2;46143 -2;45731 -1;45960 -1;45963 -1;46144 -1;47249 -1;47272 -1;47273 -1;47296 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14543 B16704.150;30962 B16704.164;33029 B16704.117;33035 B16704.155;35610 B16704.118;44160 B16704.142;45013 B16704.119;45016 B16704.143;45086 B16704.120;39850 B16704.162;41407 B16704.121;41409 B16704.156;41870 B16704.122;45730 B16704.144;45959 B16704.123;45962 B16704.145;46143 B16704.124;39850 B16704.165;41407 B16704.125;41409 B16704.157;41870 B16704.126;45730 B16704.146;45959 B16704.127;45962 B16704.147;46143 B16704.128;45731 B16704.163;45960 B16704.129;45963 B16704.158;46144 B16704.130;47249 B16704.148;47272 B16704.131;47273 B16704.149;47296 B16704.132"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14548 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-513725) 67108864, degreeTerms% "14548 1;14551 -1;24435 -1;25604 -1;33032 -2;35611 -2;33036 -2;35612 -2;41411 -4;41872 -4;45017 -1;45087 -1;45965 -2;46146 -2;45018 -1;45088 -1;45967 -2;46148 -2;47275 -1;47298 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14551 B16704.100;24435 B16704.101;25604 B16704.102;33032 B16704.103;35611 B16704.104;33036 B16704.105;35612 B16704.106;41411 B16704.107;41872 B16704.108;33036 B16704.109;35612 B16704.110;41411 B16704.111;41872 B16704.112;45017 B16704.113;45087 B16704.114;45965 B16704.115;46146 B16704.116;33032 B16704.117;35611 B16704.118;45018 B16704.119;45088 B16704.120;41411 B16704.166;41872 B16704.167;45967 B16704.123;46148 B16704.124;41411 B16704.168;41872 B16704.169;45967 B16704.127;46148 B16704.128;45965 B16704.129;46146 B16704.130;47275 B16704.131;47298 B16704.132"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-513725) 67108864, degreeTerms% "14548 1;14551 -1;24435 -1;25604 -1;33032 -2;35611 -2;33036 -2;35612 -2;41411 -4;41872 -4;45017 -1;45087 -1;45965 -2;46146 -2;45018 -1;45088 -1;45967 -2;46148 -2;47275 -1;47298 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14548 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-785107) 67108864, degreeTerms% "14548 1;14549 -1;30951 -1;33032 -2;35611 -1;39841 -2;41411 -4;41872 -2;45733 -1;45965 -2;46146 -1;44151 -1;45018 -2;45088 -1;45735 -2;45967 -4;46148 -2;47251 -1;47275 -2;47298 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14549 B16704.133;30951 B16704.134;33032 B16704.103;33032 B16704.135;35611 B16704.104;39841 B16704.136;41411 B16704.107;41411 B16704.137;41872 B16704.108;39841 B16704.138;41411 B16704.111;41411 B16704.139;41872 B16704.112;45733 B16704.140;45965 B16704.115;45965 B16704.141;46146 B16704.116;44151 B16704.142;45018 B16704.119;45018 B16704.143;45088 B16704.120;45735 B16704.144;45967 B16704.123;45967 B16704.145;46148 B16704.124;45735 B16704.146;45967 B16704.127;45967 B16704.147;46148 B16704.128;47251 B16704.148;47275 B16704.131;47275 B16704.149;47298 B16704.132"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14548 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-87403) 16777216, degreeTerms% "14548 1;14550 -1;30963 -1;33036 -2;35612 -1;39841 -2;41411 -4;41872 -2;44171 -1;45017 -2;45087 -1;45733 -2;45965 -4;46146 -2;45735 -1;45967 -2;46148 -1;47251 -1;47275 -2;47298 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14550 B16704.159;30963 B16704.160;33036 B16704.105;33036 B16704.152;35612 B16704.106;39841 B16704.136;41411 B16704.107;41411 B16704.137;41872 B16704.108;44171 B16704.161;45017 B16704.113;45017 B16704.154;45087 B16704.114;45733 B16704.140;45965 B16704.115;45965 B16704.141;46146 B16704.116;39841 B16704.170;41411 B16704.166;41411 B16704.171;41872 B16704.167;45735 B16704.144;45967 B16704.123;45967 B16704.145;46148 B16704.124;45733 B16704.163;45965 B16704.129;45965 B16704.158;46146 B16704.130;47251 B16704.148;47275 B16704.131;47275 B16704.149;47298 B16704.132"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-87403) 16777216, degreeTerms% "14548 1;14550 -1;30963 -1;33036 -2;35612 -1;39841 -2;41411 -4;41872 -2;44171 -1;45017 -2;45087 -1;45733 -2;45965 -4;46146 -2;45735 -1;45967 -2;46148 -1;47251 -1;47275 -2;47298 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 1), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14548 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-785107) 67108864, degreeTerms% "14548 1;14549 -1;30951 -1;33032 -2;35611 -1;44151 -1;45018 -2;45088 -1;39841 -2;41411 -4;41872 -2;45735 -2;45967 -4;46148 -2;45733 -1;45965 -2;46146 -1;47251 -1;47275 -2;47298 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14549 B16704.133;30951 B16704.134;33032 B16704.103;33032 B16704.135;35611 B16704.104;39841 B16704.136;41411 B16704.107;41411 B16704.137;41872 B16704.108;39841 B16704.138;41411 B16704.111;41411 B16704.139;41872 B16704.112;45733 B16704.140;45965 B16704.115;45965 B16704.141;46146 B16704.116;44151 B16704.142;45018 B16704.119;45018 B16704.143;45088 B16704.120;45735 B16704.144;45967 B16704.123;45967 B16704.145;46148 B16704.124;45735 B16704.146;45967 B16704.127;45967 B16704.147;46148 B16704.128;47251 B16704.148;47275 B16704.131;47275 B16704.149;47298 B16704.132"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14552 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3148261) 67108864, degreeTerms% "14552 1;14557 -1;24436 -1;25605 -1;33016 -1;35613 -1;33037 -2;35621 -2;41412 -2;41873 -2;45020 -1;45089 -1;45968 -1;46149 -1;33048 -1;35629 -1;45030 -1;45097 -1;41431 -2;41893 -2;45989 -2;46171 -2;46001 -1;46182 -1;47276 -1;47299 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14557 B16704.150;24436 B16704.101;25605 B16704.102;33016 B16704.103;35613 B16704.104;33037 B16704.105;35621 B16704.106;41412 B16704.107;41873 B16704.108;33037 B16704.109;35621 B16704.110;41412 B16704.111;41873 B16704.112;45020 B16704.113;45089 B16704.114;45968 B16704.115;46149 B16704.116;33048 B16704.117;35629 B16704.118;45030 B16704.119;45097 B16704.120;41431 B16704.121;41893 B16704.122;45989 B16704.123;46171 B16704.124;41431 B16704.125;41893 B16704.126;45989 B16704.127;46171 B16704.128;46001 B16704.129;46182 B16704.130;47276 B16704.131;47299 B16704.132"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14552 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1734615) 33554432, degreeTerms% "14552 1;14556 -1;24448 -1;25605 -1;33063 -1;35613 -1;33078 -2;35621 -2;41441 -2;41873 -2;45046 -1;45089 -1;46009 -1;46149 -1;33082 -1;35629 -1;45052 -1;45097 -1;41449 -2;41893 -2;46016 -2;46171 -2;46024 -1;46182 -1;47284 -1;47299 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14556 B16704.150;24448 B16704.151;25605 B16704.102;33063 B16704.135;35613 B16704.104;33078 B16704.152;35621 B16704.106;41441 B16704.137;41873 B16704.108;33078 B16704.153;35621 B16704.110;41441 B16704.139;41873 B16704.112;45046 B16704.154;45089 B16704.114;46009 B16704.141;46149 B16704.116;33082 B16704.155;35629 B16704.118;45052 B16704.143;45097 B16704.120;41449 B16704.156;41893 B16704.122;46016 B16704.145;46171 B16704.124;41449 B16704.157;41893 B16704.126;46016 B16704.147;46171 B16704.128;46024 B16704.158;46182 B16704.130;47284 B16704.149;47299 B16704.132"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14552 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1586733) 33554432, degreeTerms% "14552 1;14555 -1;30939 -1;33016 -1;33063 -1;35613 -1;39824 -2;41412 -2;41441 -2;41873 -2;45736 -1;45968 -1;46009 -1;46149 -1;44154 -1;45030 -1;45052 -1;45097 -1;45746 -2;45989 -2;46016 -2;46171 -2;47252 -1;47276 -1;47284 -1;47299 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14555 B16704.150;30939 B16704.134;33016 B16704.103;33063 B16704.135;35613 B16704.104;39824 B16704.136;41412 B16704.107;41441 B16704.137;41873 B16704.108;39824 B16704.138;41412 B16704.111;41441 B16704.139;41873 B16704.112;45736 B16704.140;45968 B16704.115;46009 B16704.141;46149 B16704.116;44154 B16704.142;45030 B16704.119;45052 B16704.143;45097 B16704.120;45746 B16704.144;45989 B16704.123;46016 B16704.145;46171 B16704.124;45746 B16704.146;45989 B16704.127;46016 B16704.147;46171 B16704.128;47252 B16704.148;47276 B16704.131;47284 B16704.149;47299 B16704.132"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14552 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1249103) 67108864, degreeTerms% "14552 1;14554 -1;30964 -1;33037 -1;33078 -1;35621 -1;39824 -1;41412 -1;41441 -1;41873 -1;44172 -1;45020 -1;45046 -1;45089 -1;45736 -1;45968 -1;46009 -1;46149 -1;39851 -1;41431 -1;41449 -1;41893 -1;45746 -1;45989 -1;46016 -1;46171 -1;45757 -1;46001 -1;46024 -1;46182 -1;47252 -1;47276 -1;47284 -1;47299 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14554 B16704.159;30964 B16704.160;33037 B16704.105;33078 B16704.152;35621 B16704.106;39824 B16704.136;41412 B16704.107;41441 B16704.137;41873 B16704.108;44172 B16704.161;45020 B16704.113;45046 B16704.154;45089 B16704.114;45736 B16704.140;45968 B16704.115;46009 B16704.141;46149 B16704.116;39851 B16704.162;41431 B16704.121;41449 B16704.156;41893 B16704.122;45746 B16704.144;45989 B16704.123;46016 B16704.145;46171 B16704.124;45757 B16704.163;46001 B16704.129;46024 B16704.158;46182 B16704.130;47252 B16704.148;47276 B16704.131;47284 B16704.149;47299 B16704.132"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16768
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16784

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14552 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1249103) 67108864, degreeTerms% "14552 1;14554 -1;30964 -1;33037 -1;33078 -1;35621 -1;39824 -1;41412 -1;41441 -1;41873 -1;44172 -1;45020 -1;45046 -1;45089 -1;45736 -1;45968 -1;46009 -1;46149 -1;39851 -1;41431 -1;41449 -1;41893 -1;45746 -1;45989 -1;46016 -1;46171 -1;45757 -1;46001 -1;46024 -1;46182 -1;47252 -1;47276 -1;47284 -1;47299 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14554 B16704.159;30964 B16704.160;33037 B16704.105;33078 B16704.152;35621 B16704.106;39824 B16704.136;41412 B16704.107;41441 B16704.137;41873 B16704.108;44172 B16704.161;45020 B16704.113;45046 B16704.154;45089 B16704.114;45736 B16704.140;45968 B16704.115;46009 B16704.141;46149 B16704.116;39851 B16704.162;41431 B16704.121;41449 B16704.156;41893 B16704.122;45746 B16704.144;45989 B16704.123;46016 B16704.145;46171 B16704.124;45757 B16704.163;46001 B16704.129;46024 B16704.158;46182 B16704.130;47252 B16704.148;47276 B16704.131;47284 B16704.149;47299 B16704.132"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14552 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3632295) 67108864, degreeTerms% "14552 1;14553 -1;30971 -1;33048 -1;33082 -1;35629 -1;44154 -1;45030 -1;45052 -1;45097 -1;39851 -2;41431 -2;41449 -2;41893 -2;45746 -2;45989 -2;46016 -2;46171 -2;45757 -1;46001 -1;46024 -1;46182 -1;47252 -1;47276 -1;47284 -1;47299 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14553 B16704.150;30971 B16704.164;33048 B16704.117;33082 B16704.155;35629 B16704.118;44154 B16704.142;45030 B16704.119;45052 B16704.143;45097 B16704.120;39851 B16704.162;41431 B16704.121;41449 B16704.156;41893 B16704.122;45746 B16704.144;45989 B16704.123;46016 B16704.145;46171 B16704.124;39851 B16704.165;41431 B16704.125;41449 B16704.157;41893 B16704.126;45746 B16704.146;45989 B16704.127;46016 B16704.147;46171 B16704.128;45757 B16704.163;46001 B16704.129;46024 B16704.158;46182 B16704.130;47252 B16704.148;47276 B16704.131;47284 B16704.149;47299 B16704.132"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14558 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-405299) 16777216, degreeTerms% "14558 1;14562 -1;24437 -1;25606 -1;33018 -2;35614 -2;41413 -1;41874 -1;33039 -2;35623 -2;41415 -2;41876 -2;45021 -2;45090 -2;45970 -2;46151 -2;41432 -1;41894 -1;45991 -2;46173 -2;47277 -1;47300 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14562 B16704.150;24437 B16704.101;25606 B16704.102;33018 B16704.103;35614 B16704.104;33018 B16704.105;35614 B16704.106;41413 B16704.107;41874 B16704.108;33039 B16704.109;35623 B16704.110;41415 B16704.111;41876 B16704.112;45021 B16704.113;45090 B16704.114;45970 B16704.115;46151 B16704.116;33039 B16704.117;35623 B16704.118;45021 B16704.119;45090 B16704.120;41415 B16704.121;41876 B16704.122;45970 B16704.123;46151 B16704.124;41432 B16704.125;41894 B16704.126;45991 B16704.127;46173 B16704.128;45991 B16704.129;46173 B16704.130;47277 B16704.131;47300 B16704.132"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14558 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-696015) 33554432, degreeTerms% "14558 1;14561 -1;24449 -1;25606 -1;33066 -2;35614 -2;41442 -1;41874 -1;33080 -2;35623 -2;41443 -2;41876 -2;45047 -2;45090 -2;46010 -2;46151 -2;41450 -1;41894 -1;46018 -2;46173 -2;47285 -1;47300 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14561 B16704.150;24449 B16704.151;25606 B16704.102;33066 B16704.135;35614 B16704.104;33066 B16704.152;35614 B16704.106;41442 B16704.137;41874 B16704.108;33080 B16704.153;35623 B16704.110;41443 B16704.139;41876 B16704.112;45047 B16704.154;45090 B16704.114;46010 B16704.141;46151 B16704.116;33080 B16704.155;35623 B16704.118;45047 B16704.143;45090 B16704.120;41443 B16704.156;41876 B16704.122;46010 B16704.145;46151 B16704.124;41450 B16704.157;41894 B16704.126;46018 B16704.147;46173 B16704.128;46018 B16704.158;46173 B16704.130;47285 B16704.149;47300 B16704.132"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14558 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-28217) 2097152, degreeTerms% "14558 1;14560 -1;30944 -1;33018 -1;33066 -1;35614 -1;39828 -1;41413 -1;41442 -1;41874 -1;39833 -1;41415 -1;41443 -1;41876 -1;45737 -2;45970 -2;46010 -2;46151 -2;44161 -1;45021 -1;45047 -1;45090 -1;45748 -1;45991 -1;46018 -1;46173 -1;47253 -1;47277 -1;47285 -1;47300 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14560 B16704.172;30944 B16704.134;33018 B16704.103;33066 B16704.135;35614 B16704.104;39828 B16704.136;41413 B16704.107;41442 B16704.137;41874 B16704.108;39833 B16704.138;41415 B16704.111;41443 B16704.139;41876 B16704.112;45737 B16704.140;45970 B16704.115;46010 B16704.141;46151 B16704.116;44161 B16704.142;45021 B16704.119;45047 B16704.143;45090 B16704.120;45737 B16704.144;45970 B16704.123;46010 B16704.145;46151 B16704.124;45748 B16704.146;45991 B16704.127;46018 B16704.147;46173 B16704.128;47253 B16704.148;47277 B16704.131;47285 B16704.149;47300 B16704.132"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14558 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-28217) 2097152, degreeTerms% "14558 1;14560 -1;30944 -1;33018 -1;33066 -1;35614 -1;39828 -1;41413 -1;41442 -1;41874 -1;44161 -1;45021 -1;45047 -1;45090 -1;45737 -2;45970 -2;46010 -2;46151 -2;39833 -1;41415 -1;41443 -1;41876 -1;45748 -1;45991 -1;46018 -1;46173 -1;47253 -1;47277 -1;47285 -1;47300 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14560 B16704.172;30944 B16704.134;33018 B16704.103;33066 B16704.135;35614 B16704.104;39828 B16704.136;41413 B16704.107;41442 B16704.137;41874 B16704.108;39833 B16704.138;41415 B16704.111;41443 B16704.139;41876 B16704.112;45737 B16704.140;45970 B16704.115;46010 B16704.141;46151 B16704.116;44161 B16704.142;45021 B16704.119;45047 B16704.143;45090 B16704.120;45737 B16704.144;45970 B16704.123;46010 B16704.145;46151 B16704.124;45748 B16704.146;45991 B16704.127;46018 B16704.147;46173 B16704.128;47253 B16704.148;47277 B16704.131;47285 B16704.149;47300 B16704.132"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14558 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-376383) 33554432, degreeTerms% "14558 1;14559 -1;30966 -1;33039 -1;33080 -1;35623 -1;39833 -1;41415 -1;41443 -1;41876 -1;44161 -1;45021 -1;45047 -1;45090 -1;45737 -1;45970 -1;46010 -1;46151 -1;39852 -1;41432 -1;41450 -1;41894 -1;45748 -2;45991 -2;46018 -2;46173 -2;47253 -1;47277 -1;47285 -1;47300 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14559 B16704.172;30966 B16704.173;33039 B16704.109;33080 B16704.153;35623 B16704.110;39833 B16704.138;41415 B16704.111;41443 B16704.139;41876 B16704.112;44161 B16704.161;45021 B16704.113;45047 B16704.154;45090 B16704.114;45737 B16704.140;45970 B16704.115;46010 B16704.141;46151 B16704.116;39852 B16704.165;41432 B16704.125;41450 B16704.157;41894 B16704.126;45748 B16704.146;45991 B16704.127;46018 B16704.147;46173 B16704.128;45748 B16704.163;45991 B16704.129;46018 B16704.158;46173 B16704.130;47253 B16704.148;47277 B16704.131;47285 B16704.149;47300 B16704.132"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14558 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-376383) 33554432, degreeTerms% "14558 1;14559 -1;30966 -1;33039 -1;33080 -1;35623 -1;44161 -1;45021 -1;45047 -1;45090 -1;39833 -1;41415 -1;41443 -1;41876 -1;45737 -1;45970 -1;46010 -1;46151 -1;39852 -1;41432 -1;41450 -1;41894 -1;45748 -2;45991 -2;46018 -2;46173 -2;47253 -1;47277 -1;47285 -1;47300 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14559 B16704.172;30966 B16704.173;33039 B16704.109;33080 B16704.153;35623 B16704.110;39833 B16704.138;41415 B16704.111;41443 B16704.139;41876 B16704.112;44161 B16704.161;45021 B16704.113;45047 B16704.154;45090 B16704.114;45737 B16704.140;45970 B16704.115;46010 B16704.141;46151 B16704.116;39852 B16704.165;41432 B16704.125;41450 B16704.157;41894 B16704.126;45748 B16704.146;45991 B16704.127;46018 B16704.147;46173 B16704.128;45748 B16704.163;45991 B16704.129;46018 B16704.158;46173 B16704.130;47253 B16704.148;47277 B16704.131;47285 B16704.149;47300 B16704.132"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14563 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1236889) 33554432, degreeTerms% "14563 1;14567 -1;24438 -1;25607 -1;33019 -2;35615 -2;33038 -2;35622 -2;41416 -4;41877 -4;45023 -1;45091 -1;45971 -2;46152 -2;45031 -1;45098 -1;45990 -2;46172 -2;47278 -1;47301 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14567 B16704.150;24438 B16704.101;25607 B16704.102;33019 B16704.103;35615 B16704.104;33038 B16704.105;35622 B16704.106;41416 B16704.107;41877 B16704.108;33038 B16704.109;35622 B16704.110;41416 B16704.111;41877 B16704.112;45023 B16704.113;45091 B16704.114;45971 B16704.115;46152 B16704.116;33019 B16704.117;35615 B16704.118;45031 B16704.119;45098 B16704.120;41416 B16704.166;41877 B16704.167;45990 B16704.123;46172 B16704.124;41416 B16704.168;41877 B16704.169;45990 B16704.127;46172 B16704.128;45971 B16704.129;46152 B16704.130;47278 B16704.131;47301 B16704.132"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14563 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2523357) 67108864, degreeTerms% "14563 1;14566 -1;24450 -1;25607 -1;33067 -2;35615 -2;33079 -2;35622 -2;41444 -4;41877 -4;45048 -1;45091 -1;46011 -2;46152 -2;45053 -1;45098 -1;46017 -2;46172 -2;47286 -1;47301 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14566 B16704.150;24450 B16704.151;25607 B16704.102;33067 B16704.135;35615 B16704.104;33079 B16704.152;35622 B16704.106;41444 B16704.137;41877 B16704.108;33079 B16704.153;35622 B16704.110;41444 B16704.139;41877 B16704.112;45048 B16704.154;45091 B16704.114;46011 B16704.141;46152 B16704.116;33067 B16704.155;35615 B16704.118;45053 B16704.143;45098 B16704.120;41444 B16704.171;41877 B16704.167;46017 B16704.145;46172 B16704.124;41444 B16704.174;41877 B16704.169;46017 B16704.147;46172 B16704.128;46011 B16704.158;46152 B16704.130;47286 B16704.149;47301 B16704.132"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14563 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-649069) 67108864, degreeTerms% "14563 1;14564 -1;30945 -1;33019 -1;33067 -1;35615 -1;39834 -2;41416 -2;41444 -2;41877 -2;45738 -1;45971 -1;46011 -1;46152 -1;44157 -1;45031 -1;45053 -1;45098 -1;45747 -2;45990 -2;46017 -2;46172 -2;47254 -1;47278 -1;47286 -1;47301 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14564 B16704.133;30945 B16704.134;33019 B16704.103;33067 B16704.135;35615 B16704.104;39834 B16704.136;41416 B16704.107;41444 B16704.137;41877 B16704.108;39834 B16704.138;41416 B16704.111;41444 B16704.139;41877 B16704.112;45738 B16704.140;45971 B16704.115;46011 B16704.141;46152 B16704.116;44157 B16704.142;45031 B16704.119;45053 B16704.143;45098 B16704.120;45747 B16704.144;45990 B16704.123;46017 B16704.145;46172 B16704.124;45747 B16704.146;45990 B16704.127;46017 B16704.147;46172 B16704.128;47254 B16704.148;47278 B16704.131;47286 B16704.149;47301 B16704.132"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14563 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2352869) 67108864, degreeTerms% "14563 1;14565 -1;30965 -1;33038 -1;33079 -1;35622 -1;39834 -2;41416 -2;41444 -2;41877 -2;44173 -1;45023 -1;45048 -1;45091 -1;45738 -2;45971 -2;46011 -2;46152 -2;45747 -1;45990 -1;46017 -1;46172 -1;47254 -1;47278 -1;47286 -1;47301 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14565 B16704.159;30965 B16704.160;33038 B16704.105;33079 B16704.152;35622 B16704.106;39834 B16704.136;41416 B16704.107;41444 B16704.137;41877 B16704.108;44173 B16704.161;45023 B16704.113;45048 B16704.154;45091 B16704.114;45738 B16704.140;45971 B16704.115;46011 B16704.141;46152 B16704.116;39834 B16704.170;41416 B16704.166;41444 B16704.171;41877 B16704.167;45747 B16704.144;45990 B16704.123;46017 B16704.145;46172 B16704.124;45738 B16704.163;45971 B16704.129;46011 B16704.158;46152 B16704.130;47254 B16704.148;47278 B16704.131;47286 B16704.149;47301 B16704.132"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-2352869) 67108864, degreeTerms% "14563 1;14565 -1;30965 -1;33038 -1;33079 -1;35622 -1;39834 -2;41416 -2;41444 -2;41877 -2;44173 -1;45023 -1;45048 -1;45091 -1;45738 -2;45971 -2;46011 -2;46152 -2;45747 -1;45990 -1;46017 -1;46172 -1;47254 -1;47278 -1;47286 -1;47301 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14563 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-649069) 67108864, degreeTerms% "14563 1;14564 -1;30945 -1;33019 -1;33067 -1;35615 -1;44157 -1;45031 -1;45053 -1;45098 -1;39834 -2;41416 -2;41444 -2;41877 -2;45747 -2;45990 -2;46017 -2;46172 -2;45738 -1;45971 -1;46011 -1;46152 -1;47254 -1;47278 -1;47286 -1;47301 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14564 B16704.133;30945 B16704.134;33019 B16704.103;33067 B16704.135;35615 B16704.104;39834 B16704.136;41416 B16704.107;41444 B16704.137;41877 B16704.108;39834 B16704.138;41416 B16704.111;41444 B16704.139;41877 B16704.112;45738 B16704.140;45971 B16704.115;46011 B16704.141;46152 B16704.116;44157 B16704.142;45031 B16704.119;45053 B16704.143;45098 B16704.120;45747 B16704.144;45990 B16704.123;46017 B16704.145;46172 B16704.124;45747 B16704.146;45990 B16704.127;46017 B16704.147;46172 B16704.128;47254 B16704.148;47278 B16704.131;47286 B16704.149;47301 B16704.132"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14568 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-23995) 8388608, degreeTerms% "14568 1;14572 -1;24440 -1;25609 -1;33021 -1;35616 -1;33044 -2;35624 -2;41417 -2;41878 -2;45024 -1;45092 -1;45972 -1;46153 -1;33054 -1;35631 -1;45034 -1;45099 -1;41435 -2;41895 -2;45993 -2;46174 -2;46004 -1;46183 -1;47279 -1;47302 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14572 B16704.100;24440 B16704.101;25609 B16704.102;33021 B16704.103;35616 B16704.104;33044 B16704.105;35624 B16704.106;41417 B16704.107;41878 B16704.108;33044 B16704.109;35624 B16704.110;41417 B16704.111;41878 B16704.112;45024 B16704.113;45092 B16704.114;45972 B16704.115;46153 B16704.116;33054 B16704.117;35631 B16704.118;45034 B16704.119;45099 B16704.120;41435 B16704.121;41895 B16704.122;45993 B16704.123;46174 B16704.124;41435 B16704.125;41895 B16704.126;45993 B16704.127;46174 B16704.128;46004 B16704.129;46183 B16704.130;47279 B16704.131;47302 B16704.132"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-23995) 8388608, degreeTerms% "14568 1;14572 -1;24440 -1;25609 -1;33021 -1;35616 -1;33044 -2;35624 -2;41417 -2;41878 -2;45024 -1;45092 -1;45972 -1;46153 -1;33054 -1;35631 -1;45034 -1;45099 -1;41435 -2;41895 -2;45993 -2;46174 -2;46004 -1;46183 -1;47279 -1;47302 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows16784
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16800

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14568 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-491829) 33554432, degreeTerms% "14568 1;14571 -1;30940 -1;33021 -2;35616 -1;39825 -2;41417 -4;41878 -2;45739 -1;45972 -2;46153 -1;44155 -1;45034 -2;45099 -1;45749 -2;45993 -4;46174 -2;47255 -1;47279 -2;47302 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14571 B16704.150;30940 B16704.134;33021 B16704.103;33021 B16704.135;35616 B16704.104;39825 B16704.136;41417 B16704.107;41417 B16704.137;41878 B16704.108;39825 B16704.138;41417 B16704.111;41417 B16704.139;41878 B16704.112;45739 B16704.140;45972 B16704.115;45972 B16704.141;46153 B16704.116;44155 B16704.142;45034 B16704.119;45034 B16704.143;45099 B16704.120;45749 B16704.144;45993 B16704.123;45993 B16704.145;46174 B16704.124;45749 B16704.146;45993 B16704.127;45993 B16704.147;46174 B16704.128;47255 B16704.148;47279 B16704.131;47279 B16704.149;47302 B16704.132"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14568 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-55661) 33554432, degreeTerms% "14568 1;14570 -1;30967 -1;33044 -2;35624 -1;39825 -1;41417 -2;41878 -1;44174 -1;45024 -2;45092 -1;45739 -1;45972 -2;46153 -1;39853 -1;41435 -2;41895 -1;45749 -1;45993 -2;46174 -1;45758 -1;46004 -2;46183 -1;47255 -1;47279 -2;47302 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14570 B16704.159;30967 B16704.160;33044 B16704.105;33044 B16704.152;35624 B16704.106;39825 B16704.136;41417 B16704.107;41417 B16704.137;41878 B16704.108;44174 B16704.161;45024 B16704.113;45024 B16704.154;45092 B16704.114;45739 B16704.140;45972 B16704.115;45972 B16704.141;46153 B16704.116;39853 B16704.162;41435 B16704.121;41435 B16704.156;41895 B16704.122;45749 B16704.144;45993 B16704.123;45993 B16704.145;46174 B16704.124;45758 B16704.163;46004 B16704.129;46004 B16704.158;46183 B16704.130;47255 B16704.148;47279 B16704.131;47279 B16704.149;47302 B16704.132"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-55661) 33554432, degreeTerms% "14568 1;14570 -1;30967 -1;33044 -2;35624 -1;39825 -1;41417 -2;41878 -1;44174 -1;45024 -2;45092 -1;45739 -1;45972 -2;46153 -1;39853 -1;41435 -2;41895 -1;45749 -1;45993 -2;46174 -1;45758 -1;46004 -2;46183 -1;47255 -1;47279 -2;47302 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14568 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1366309) 67108864, degreeTerms% "14568 1;14569 -1;30972 -1;33054 -2;35631 -1;44155 -1;45034 -2;45099 -1;39853 -2;41435 -4;41895 -2;45749 -2;45993 -4;46174 -2;45758 -1;46004 -2;46183 -1;47255 -1;47279 -2;47302 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14569 B16704.150;30972 B16704.164;33054 B16704.117;33054 B16704.155;35631 B16704.118;44155 B16704.142;45034 B16704.119;45034 B16704.143;45099 B16704.120;39853 B16704.162;41435 B16704.121;41435 B16704.156;41895 B16704.122;45749 B16704.144;45993 B16704.123;45993 B16704.145;46174 B16704.124;39853 B16704.165;41435 B16704.125;41435 B16704.157;41895 B16704.126;45749 B16704.146;45993 B16704.127;45993 B16704.147;46174 B16704.128;45758 B16704.163;46004 B16704.129;46004 B16704.158;46183 B16704.130;47255 B16704.148;47279 B16704.131;47279 B16704.149;47302 B16704.132"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14573 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-173335) 67108864, degreeTerms% "14573 1;14576 -1;24441 -1;25610 -1;33024 -1;35617 -2;33041 -1;41418 -1;41879 -1;33046 -1;35626 -2;41419 -1;41881 -2;45025 -1;45093 -2;45973 -1;46155 -2;33053 -1;45033 -1;41433 -1;45992 -1;41436 -1;41896 -1;45995 -1;46176 -2;46003 -1;47280 -1;47303 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14576 B16704.175;24441 B16704.101;25610 B16704.102;33024 B16704.103;35617 B16704.104;33041 B16704.105;35617 B16704.176;41418 B16704.107;41879 B16704.108;33046 B16704.109;35626 B16704.110;41419 B16704.111;41881 B16704.112;45025 B16704.113;45093 B16704.114;45973 B16704.115;46155 B16704.116;33053 B16704.117;35626 B16704.177;45033 B16704.119;45093 B16704.178;41433 B16704.121;41881 B16704.179;45992 B16704.123;46155 B16704.180;41436 B16704.125;41896 B16704.126;45995 B16704.127;46176 B16704.128;46003 B16704.129;46176 B16704.181;47280 B16704.131;47303 B16704.132"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14573 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-173335) 67108864, degreeTerms% "14573 1;14576 -1;24441 -1;25610 -1;33041 -1;35617 -2;33024 -1;41418 -1;41879 -1;33053 -1;35626 -2;41433 -1;41881 -2;45033 -1;45093 -2;45992 -1;46155 -2;33046 -1;45025 -1;41419 -1;45973 -1;41436 -1;41896 -1;46003 -1;46176 -2;45995 -1;47280 -1;47303 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14576 B16704.175;24441 B16704.101;25610 B16704.102;33024 B16704.103;35617 B16704.104;33041 B16704.105;35617 B16704.176;41418 B16704.107;41879 B16704.108;33046 B16704.109;35626 B16704.110;41419 B16704.111;41881 B16704.112;45025 B16704.113;45093 B16704.114;45973 B16704.115;46155 B16704.116;33053 B16704.117;35626 B16704.177;45033 B16704.119;45093 B16704.178;41433 B16704.121;41881 B16704.179;45992 B16704.123;46155 B16704.180;41436 B16704.125;41896 B16704.126;45995 B16704.127;46176 B16704.128;46003 B16704.129;46176 B16704.181;47280 B16704.131;47303 B16704.132"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14573 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1012441) 67108864, degreeTerms% "14573 1;14575 -1;30946 -1;33024 -1;33041 -1;35617 -1;39829 -1;41418 -2;41879 -1;39835 -1;41419 -1;41433 -1;41881 -1;45740 -2;45973 -2;45992 -2;46155 -2;44162 -1;45033 -1;45025 -1;45093 -1;45751 -1;45995 -1;46003 -1;46176 -1;47256 -1;47280 -2;47303 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14575 B16704.175;30946 B16704.134;33024 B16704.103;33041 B16704.135;35617 B16704.104;39829 B16704.136;41418 B16704.107;41418 B16704.182;41879 B16704.108;39835 B16704.138;41419 B16704.111;41433 B16704.139;41881 B16704.112;45740 B16704.140;45973 B16704.115;45992 B16704.141;46155 B16704.116;44162 B16704.142;45033 B16704.119;45025 B16704.143;45093 B16704.178;45740 B16704.183;45992 B16704.123;45973 B16704.145;46155 B16704.180;45751 B16704.146;45995 B16704.127;46003 B16704.147;46176 B16704.128;47256 B16704.148;47280 B16704.131;47280 B16704.184;47303 B16704.132"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14573 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1012441) 67108864, degreeTerms% "14573 1;14575 -1;30946 -1;33041 -1;33024 -1;35617 -1;39829 -1;41418 -2;41879 -1;44162 -1;45025 -1;45033 -1;45093 -1;45740 -2;45973 -2;45992 -2;46155 -2;39835 -1;41433 -1;41419 -1;41881 -1;45751 -1;46003 -1;45995 -1;46176 -1;47256 -1;47280 -2;47303 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14575 B16704.175;30946 B16704.134;33024 B16704.103;33041 B16704.135;35617 B16704.104;39829 B16704.136;41418 B16704.107;41418 B16704.182;41879 B16704.108;39835 B16704.138;41419 B16704.111;41433 B16704.139;41881 B16704.112;45740 B16704.140;45973 B16704.115;45992 B16704.141;46155 B16704.116;44162 B16704.142;45033 B16704.119;45025 B16704.143;45093 B16704.178;45740 B16704.183;45992 B16704.123;45973 B16704.145;46155 B16704.180;45751 B16704.146;45995 B16704.127;46003 B16704.147;46176 B16704.128;47256 B16704.148;47280 B16704.131;47280 B16704.184;47303 B16704.132"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14573 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-399803) 67108864, degreeTerms% "14573 1;14574 -1;30969 -1;33046 -1;33053 -1;35626 -1;39835 -1;41419 -1;41433 -1;41881 -1;44162 -1;45025 -1;45033 -1;45093 -1;45740 -1;45973 -1;45992 -1;46155 -1;39854 -1;41436 -2;41896 -1;45751 -2;45995 -2;46003 -2;46176 -2;47256 -1;47280 -2;47303 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14574 B16704.175;30969 B16704.173;33046 B16704.109;33053 B16704.153;35626 B16704.110;39835 B16704.138;41419 B16704.111;41433 B16704.139;41881 B16704.112;44162 B16704.185;45025 B16704.113;45033 B16704.154;45093 B16704.114;45740 B16704.140;45973 B16704.115;45992 B16704.141;46155 B16704.116;39854 B16704.165;41436 B16704.125;41436 B16704.174;41896 B16704.126;45751 B16704.146;45995 B16704.127;46003 B16704.147;46176 B16704.128;45751 B16704.186;46003 B16704.129;45995 B16704.158;46176 B16704.181;47256 B16704.148;47280 B16704.131;47280 B16704.184;47303 B16704.132"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14573 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-399803) 67108864, degreeTerms% "14573 1;14574 -1;30969 -1;33053 -1;33046 -1;35626 -1;44162 -1;45033 -1;45025 -1;45093 -1;39835 -1;41433 -1;41419 -1;41881 -1;45740 -1;45992 -1;45973 -1;46155 -1;39854 -1;41436 -2;41896 -1;45751 -2;45995 -2;46003 -2;46176 -2;47256 -1;47280 -2;47303 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14574 B16704.175;30969 B16704.173;33046 B16704.109;33053 B16704.153;35626 B16704.110;39835 B16704.138;41419 B16704.111;41433 B16704.139;41881 B16704.112;44162 B16704.185;45025 B16704.113;45033 B16704.154;45093 B16704.114;45740 B16704.140;45973 B16704.115;45992 B16704.141;46155 B16704.116;39854 B16704.165;41436 B16704.125;41436 B16704.174;41896 B16704.126;45751 B16704.146;45995 B16704.127;46003 B16704.147;46176 B16704.128;45751 B16704.186;46003 B16704.129;45995 B16704.158;46176 B16704.181;47256 B16704.148;47280 B16704.131;47280 B16704.184;47303 B16704.132"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14577 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-898033) 67108864, degreeTerms% "14577 1;14580 -1;24442 -1;25611 -1;33025 -1;35618 -2;33045 -2;35625 -2;41420 -2;41882 -4;45026 -1;45094 -1;45974 -1;46156 -2;33050 -1;45035 -1;45100 -1;41434 -2;45994 -2;46175 -2;46002 -1;47281 -1;47304 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14580 B16704.187;24442 B16704.101;25611 B16704.102;33025 B16704.103;35618 B16704.104;33045 B16704.105;35625 B16704.106;41420 B16704.107;41882 B16704.108;33045 B16704.109;35625 B16704.110;41420 B16704.111;41882 B16704.112;45026 B16704.113;45094 B16704.114;45974 B16704.115;46156 B16704.116;33050 B16704.117;35618 B16704.177;45035 B16704.119;45100 B16704.120;41434 B16704.121;41882 B16704.188;45994 B16704.123;46175 B16704.124;41434 B16704.125;41882 B16704.189;45994 B16704.127;46175 B16704.128;46002 B16704.129;46156 B16704.181;47281 B16704.131;47304 B16704.132"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14577 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-898033) 67108864, degreeTerms% "14577 1;14580 -1;24442 -1;25611 -1;33050 -1;35618 -2;33045 -2;35625 -2;41434 -2;41882 -4;45026 -1;45094 -1;46002 -1;46156 -2;33025 -1;45035 -1;45100 -1;41420 -2;45994 -2;46175 -2;45974 -1;47281 -1;47304 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14580 B16704.187;24442 B16704.101;25611 B16704.102;33025 B16704.103;35618 B16704.104;33045 B16704.105;35625 B16704.106;41420 B16704.107;41882 B16704.108;33045 B16704.109;35625 B16704.110;41420 B16704.111;41882 B16704.112;45026 B16704.113;45094 B16704.114;45974 B16704.115;46156 B16704.116;33050 B16704.117;35618 B16704.177;45035 B16704.119;45100 B16704.120;41434 B16704.121;41882 B16704.188;45994 B16704.123;46175 B16704.124;41434 B16704.125;41882 B16704.189;45994 B16704.127;46175 B16704.128;46002 B16704.129;46156 B16704.181;47281 B16704.131;47304 B16704.132"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14577 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-81631) 4194304, degreeTerms% "14577 1;14578 -1;30947 -1;33025 -1;33050 -1;35618 -1;39836 -2;41420 -2;41434 -2;41882 -2;45741 -1;45974 -1;46002 -1;46156 -1;44158 -1;45035 -2;45100 -1;45750 -2;45994 -4;46175 -2;47257 -1;47281 -2;47304 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14578 B16704.187;30947 B16704.134;33025 B16704.103;33050 B16704.135;35618 B16704.104;39836 B16704.136;41420 B16704.107;41434 B16704.182;41882 B16704.108;39836 B16704.138;41420 B16704.111;41434 B16704.190;41882 B16704.112;45741 B16704.140;45974 B16704.115;46002 B16704.141;46156 B16704.116;44158 B16704.142;45035 B16704.119;45035 B16704.191;45100 B16704.120;45750 B16704.144;45994 B16704.123;45994 B16704.192;46175 B16704.124;45750 B16704.146;45994 B16704.127;45994 B16704.193;46175 B16704.128;47257 B16704.148;47281 B16704.131;47281 B16704.194;47304 B16704.132"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14577 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1506487) 67108864, degreeTerms% "14577 1;14579 -1;30968 -1;33045 -2;35625 -1;39836 -2;41420 -2;41434 -2;41882 -2;44175 -1;45026 -2;45094 -1;45741 -2;45974 -2;46002 -2;46156 -2;45750 -1;45994 -2;46175 -1;47257 -1;47281 -2;47304 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14579 B16704.159;30968 B16704.160;33045 B16704.105;33045 B16704.195;35625 B16704.106;39836 B16704.136;41420 B16704.107;41434 B16704.182;41882 B16704.108;44175 B16704.161;45026 B16704.113;45026 B16704.196;45094 B16704.114;45741 B16704.140;45974 B16704.115;46002 B16704.141;46156 B16704.116;39836 B16704.197;41434 B16704.121;41420 B16704.171;41882 B16704.188;45750 B16704.144;45994 B16704.123;45994 B16704.192;46175 B16704.124;45741 B16704.186;46002 B16704.129;45974 B16704.158;46156 B16704.181;47257 B16704.148;47281 B16704.131;47281 B16704.194;47304 B16704.132"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1506487) 67108864, degreeTerms% "14577 1;14579 -1;30968 -1;33045 -2;35625 -1;39836 -2;41420 -2;41434 -2;41882 -2;44175 -1;45026 -2;45094 -1;45741 -2;45974 -2;46002 -2;46156 -2;45750 -1;45994 -2;46175 -1;47257 -1;47281 -2;47304 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14577 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-81631) 4194304, degreeTerms% "14577 1;14578 -1;30947 -1;33050 -1;33025 -1;35618 -1;44158 -1;45035 -2;45100 -1;39836 -2;41434 -2;41420 -2;41882 -2;45750 -2;45994 -4;46175 -2;45741 -1;46002 -1;45974 -1;46156 -1;47257 -1;47281 -2;47304 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14578 B16704.187;30947 B16704.134;33025 B16704.103;33050 B16704.135;35618 B16704.104;39836 B16704.136;41420 B16704.107;41434 B16704.182;41882 B16704.108;39836 B16704.138;41420 B16704.111;41434 B16704.190;41882 B16704.112;45741 B16704.140;45974 B16704.115;46002 B16704.141;46156 B16704.116;44158 B16704.142;45035 B16704.119;45035 B16704.191;45100 B16704.120;45750 B16704.144;45994 B16704.123;45994 B16704.192;46175 B16704.124;45750 B16704.146;45994 B16704.127;45994 B16704.193;46175 B16704.128;47257 B16704.148;47281 B16704.131;47281 B16704.194;47304 B16704.132"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows16800
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16816

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14581 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1452981) 67108864, degreeTerms% "14581 1;14586 -1;24443 -1;25613 -1;33022 -1;35619 -1;33047 -2;35628 -2;41422 -2;41884 -2;45027 -1;45095 -1;45976 -1;46158 -1;33051 -1;35633 -1;45037 -1;45102 -1;41440 -2;41900 -2;46000 -2;46181 -2;46006 -1;46185 -1;47282 -1;47305 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14586 B16704.150;24443 B16704.101;25613 B16704.102;33022 B16704.103;35619 B16704.104;33047 B16704.105;35628 B16704.106;41422 B16704.107;41884 B16704.108;33047 B16704.109;35628 B16704.110;41422 B16704.111;41884 B16704.112;45027 B16704.113;45095 B16704.114;45976 B16704.115;46158 B16704.116;33051 B16704.117;35633 B16704.118;45037 B16704.119;45102 B16704.120;41440 B16704.121;41900 B16704.122;46000 B16704.123;46181 B16704.124;41440 B16704.125;41900 B16704.126;46000 B16704.127;46181 B16704.128;46006 B16704.129;46185 B16704.130;47282 B16704.131;47305 B16704.132"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14581 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-586019) 33554432, degreeTerms% "14581 1;14585 -1;24451 -1;25613 -1;33064 -1;35619 -1;33081 -2;35628 -2;41446 -2;41884 -2;45049 -1;45095 -1;46013 -1;46158 -1;33072 -1;35633 -1;45055 -1;45102 -1;41454 -2;41900 -2;46023 -2;46181 -2;46026 -1;46185 -1;47290 -1;47305 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14585 B16704.150;24451 B16704.151;25613 B16704.102;33064 B16704.135;35619 B16704.104;33081 B16704.152;35628 B16704.106;41446 B16704.137;41884 B16704.108;33081 B16704.153;35628 B16704.110;41446 B16704.139;41884 B16704.112;45049 B16704.154;45095 B16704.114;46013 B16704.141;46158 B16704.116;33072 B16704.155;35633 B16704.118;45055 B16704.143;45102 B16704.120;41454 B16704.156;41900 B16704.122;46023 B16704.145;46181 B16704.124;41454 B16704.157;41900 B16704.126;46023 B16704.147;46181 B16704.128;46026 B16704.158;46185 B16704.130;47290 B16704.149;47305 B16704.132"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14581 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-161907) 8388608, degreeTerms% "14581 1;14584 -1;30941 -1;33022 -1;33064 -1;35619 -1;39826 -2;41422 -2;41446 -2;41884 -2;45743 -1;45976 -1;46013 -1;46158 -1;44149 -1;45037 -1;45055 -1;45102 -1;45756 -2;46000 -2;46023 -2;46181 -2;47261 -1;47282 -1;47290 -1;47305 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14584 B16704.150;30941 B16704.134;33022 B16704.103;33064 B16704.135;35619 B16704.104;39826 B16704.136;41422 B16704.107;41446 B16704.137;41884 B16704.108;39826 B16704.138;41422 B16704.111;41446 B16704.139;41884 B16704.112;45743 B16704.140;45976 B16704.115;46013 B16704.141;46158 B16704.116;44149 B16704.142;45037 B16704.119;45055 B16704.143;45102 B16704.120;45756 B16704.144;46000 B16704.123;46023 B16704.145;46181 B16704.124;45756 B16704.146;46000 B16704.127;46023 B16704.147;46181 B16704.128;47261 B16704.148;47282 B16704.131;47290 B16704.149;47305 B16704.132"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14581 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-478351) 33554432, degreeTerms% "14581 1;14583 -1;30970 -1;33047 -1;33081 -1;35628 -1;39826 -1;41422 -1;41446 -1;41884 -1;44176 -1;45027 -1;45049 -1;45095 -1;45743 -1;45976 -1;46013 -1;46158 -1;39843 -1;41440 -1;41454 -1;41900 -1;45756 -1;46000 -1;46023 -1;46181 -1;45760 -1;46006 -1;46026 -1;46185 -1;47261 -1;47282 -1;47290 -1;47305 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14583 B16704.159;30970 B16704.160;33047 B16704.105;33081 B16704.152;35628 B16704.106;39826 B16704.136;41422 B16704.107;41446 B16704.137;41884 B16704.108;44176 B16704.161;45027 B16704.113;45049 B16704.154;45095 B16704.114;45743 B16704.140;45976 B16704.115;46013 B16704.141;46158 B16704.116;39843 B16704.170;41440 B16704.121;41454 B16704.156;41900 B16704.122;45756 B16704.144;46000 B16704.123;46023 B16704.145;46181 B16704.124;45760 B16704.163;46006 B16704.129;46026 B16704.158;46185 B16704.130;47261 B16704.148;47282 B16704.131;47290 B16704.149;47305 B16704.132"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-478351) 33554432, degreeTerms% "14581 1;14583 -1;30970 -1;33047 -1;33081 -1;35628 -1;39826 -1;41422 -1;41446 -1;41884 -1;44176 -1;45027 -1;45049 -1;45095 -1;45743 -1;45976 -1;46013 -1;46158 -1;39843 -1;41440 -1;41454 -1;41900 -1;45756 -1;46000 -1;46023 -1;46181 -1;45760 -1;46006 -1;46026 -1;46185 -1;47261 -1;47282 -1;47290 -1;47305 -1"⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14581 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-312249) 16777216, degreeTerms% "14581 1;14582 -1;30953 -1;33051 -1;33072 -1;35633 -1;44149 -1;45037 -1;45055 -1;45102 -1;39843 -2;41440 -2;41454 -2;41900 -2;45756 -2;46000 -2;46023 -2;46181 -2;45760 -1;46006 -1;46026 -1;46185 -1;47261 -1;47282 -1;47290 -1;47305 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14582 B16704.150;30953 B16704.164;33051 B16704.117;33072 B16704.155;35633 B16704.118;44149 B16704.142;45037 B16704.119;45055 B16704.143;45102 B16704.120;39843 B16704.170;41440 B16704.121;41454 B16704.156;41900 B16704.122;45756 B16704.144;46000 B16704.123;46023 B16704.145;46181 B16704.124;39843 B16704.198;41440 B16704.125;41454 B16704.157;41900 B16704.126;45756 B16704.146;46000 B16704.127;46023 B16704.147;46181 B16704.128;45760 B16704.163;46006 B16704.129;46026 B16704.158;46185 B16704.130;47261 B16704.148;47282 B16704.131;47290 B16704.149;47305 B16704.132"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14587 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-941349) 67108864, degreeTerms% "14587 1;14592 -1;24444 -1;25614 -1;33026 -1;35620 -1;33042 -2;35627 -2;41424 -2;41886 -2;45028 -1;45096 -1;45978 -1;46160 -1;33055 -1;35635 -1;45036 -1;45101 -1;41438 -2;41898 -2;45997 -2;46178 -2;46008 -1;46187 -1;47283 -1;47306 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14592 B16704.150;24444 B16704.101;25614 B16704.102;33026 B16704.103;35620 B16704.104;33042 B16704.105;35627 B16704.106;41424 B16704.107;41886 B16704.108;33042 B16704.109;35627 B16704.110;41424 B16704.111;41886 B16704.112;45028 B16704.113;45096 B16704.114;45978 B16704.115;46160 B16704.116;33055 B16704.117;35635 B16704.118;45036 B16704.119;45101 B16704.120;41438 B16704.121;41898 B16704.122;45997 B16704.123;46178 B16704.124;41438 B16704.125;41898 B16704.126;45997 B16704.127;46178 B16704.128;46008 B16704.129;46187 B16704.130;47283 B16704.131;47306 B16704.132"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14587 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1114457) 67108864, degreeTerms% "14587 1;14591 -1;24452 -1;25614 -1;33068 -1;35620 -1;33071 -2;35627 -2;41448 -2;41886 -2;45050 -1;45096 -1;46015 -1;46160 -1;33083 -1;35635 -1;45054 -1;45101 -1;41452 -2;41898 -2;46020 -2;46178 -2;46028 -1;46187 -1;47291 -1;47306 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14591 B16704.150;24452 B16704.151;25614 B16704.102;33068 B16704.135;35620 B16704.104;33071 B16704.152;35627 B16704.106;41448 B16704.137;41886 B16704.108;33071 B16704.153;35627 B16704.110;41448 B16704.139;41886 B16704.112;45050 B16704.154;45096 B16704.114;46015 B16704.141;46160 B16704.116;33083 B16704.155;35635 B16704.118;45054 B16704.143;45101 B16704.120;41452 B16704.156;41898 B16704.122;46020 B16704.145;46178 B16704.124;41452 B16704.157;41898 B16704.126;46020 B16704.147;46178 B16704.128;46028 B16704.158;46187 B16704.130;47291 B16704.149;47306 B16704.132"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14587 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-424267) 33554432, degreeTerms% "14587 1;14590 -1;30948 -1;33026 -1;33068 -1;35620 -1;39830 -2;41424 -2;41448 -2;41886 -2;45745 -1;45978 -1;46015 -1;46160 -1;44163 -1;45036 -1;45054 -1;45101 -1;45753 -2;45997 -2;46020 -2;46178 -2;47262 -1;47283 -1;47291 -1;47306 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14590 B16704.150;30948 B16704.134;33026 B16704.103;33068 B16704.135;35620 B16704.104;39830 B16704.136;41424 B16704.107;41448 B16704.137;41886 B16704.108;39830 B16704.138;41424 B16704.111;41448 B16704.139;41886 B16704.112;45745 B16704.140;45978 B16704.115;46015 B16704.141;46160 B16704.116;44163 B16704.142;45036 B16704.119;45054 B16704.143;45101 B16704.120;45753 B16704.144;45997 B16704.123;46020 B16704.145;46178 B16704.124;45753 B16704.146;45997 B16704.127;46020 B16704.147;46178 B16704.128;47262 B16704.148;47283 B16704.131;47291 B16704.149;47306 B16704.132"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14587 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-578563) 33554432, degreeTerms% "14587 1;14589 -1;30952 -1;33042 -1;33071 -1;35627 -1;39830 -1;41424 -1;41448 -1;41886 -1;44152 -1;45028 -1;45050 -1;45096 -1;45745 -1;45978 -1;46015 -1;46160 -1;39842 -1;41438 -1;41452 -1;41898 -1;45753 -1;45997 -1;46020 -1;46178 -1;45762 -1;46008 -1;46028 -1;46187 -1;47262 -1;47283 -1;47291 -1;47306 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14589 B16704.159;30952 B16704.160;33042 B16704.105;33071 B16704.152;35627 B16704.106;39830 B16704.136;41424 B16704.107;41448 B16704.137;41886 B16704.108;44152 B16704.161;45028 B16704.113;45050 B16704.154;45096 B16704.114;45745 B16704.140;45978 B16704.115;46015 B16704.141;46160 B16704.116;39842 B16704.162;41438 B16704.121;41452 B16704.156;41898 B16704.122;45753 B16704.144;45997 B16704.123;46020 B16704.145;46178 B16704.124;45762 B16704.163;46008 B16704.129;46028 B16704.158;46187 B16704.130;47262 B16704.148;47283 B16704.131;47291 B16704.149;47306 B16704.132"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-578563) 33554432, degreeTerms% "14587 1;14589 -1;30952 -1;33042 -1;33071 -1;35627 -1;39830 -1;41424 -1;41448 -1;41886 -1;44152 -1;45028 -1;45050 -1;45096 -1;45745 -1;45978 -1;46015 -1;46160 -1;39842 -1;41438 -1;41452 -1;41898 -1;45753 -1;45997 -1;46020 -1;46178 -1;45762 -1;46008 -1;46028 -1;46187 -1;47262 -1;47283 -1;47291 -1;47306 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14587 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-488397) 33554432, degreeTerms% "14587 1;14588 -1;30973 -1;33055 -1;33083 -1;35635 -1;44163 -1;45036 -1;45054 -1;45101 -1;39842 -2;41438 -2;41452 -2;41898 -2;45753 -2;45997 -2;46020 -2;46178 -2;45762 -1;46008 -1;46028 -1;46187 -1;47262 -1;47283 -1;47291 -1;47306 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14588 B16704.150;30973 B16704.164;33055 B16704.117;33083 B16704.155;35635 B16704.118;44163 B16704.142;45036 B16704.119;45054 B16704.143;45101 B16704.120;39842 B16704.162;41438 B16704.121;41452 B16704.156;41898 B16704.122;45753 B16704.144;45997 B16704.123;46020 B16704.145;46178 B16704.124;39842 B16704.165;41438 B16704.125;41452 B16704.157;41898 B16704.126;45753 B16704.146;45997 B16704.127;46020 B16704.147;46178 B16704.128;45762 B16704.163;46008 B16704.129;46028 B16704.158;46187 B16704.130;47262 B16704.148;47283 B16704.131;47291 B16704.149;47306 B16704.132"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14593 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-15139) 1048576, degreeTerms% "14593 1;14596 -1;24453 -1;25618 -1;33069 -2;35636 -2;33084 -2;35639 -2;41459 -4;41905 -4;45058 -1;45104 -1;46033 -2;46192 -2;45061 -1;45106 -1;46039 -2;46198 -2;47292 -1;47307 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14596 B16704.100;24453 B16704.101;25618 B16704.102;33069 B16704.103;35636 B16704.104;33084 B16704.105;35639 B16704.106;41459 B16704.107;41905 B16704.108;33084 B16704.109;35639 B16704.110;41459 B16704.111;41905 B16704.112;45058 B16704.113;45104 B16704.114;46033 B16704.115;46192 B16704.116;33069 B16704.117;35636 B16704.118;45061 B16704.119;45106 B16704.120;41459 B16704.166;41905 B16704.167;46039 B16704.123;46198 B16704.124;41459 B16704.168;41905 B16704.169;46039 B16704.127;46198 B16704.128;46033 B16704.129;46192 B16704.130;47292 B16704.131;47307 B16704.132"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-15139) 1048576, degreeTerms% "14593 1;14596 -1;24453 -1;25618 -1;33069 -2;35636 -2;33084 -2;35639 -2;41459 -4;41905 -4;45058 -1;45104 -1;46033 -2;46192 -2;45061 -1;45106 -1;46039 -2;46198 -2;47292 -1;47307 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14593 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-939933) 67108864, degreeTerms% "14593 1;14594 -1;30949 -1;33069 -2;35636 -1;39837 -2;41459 -4;41905 -2;45767 -1;46033 -2;46192 -1;44148 -1;45061 -2;45106 -1;45773 -2;46039 -4;46198 -2;47268 -1;47292 -2;47307 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14594 B16704.133;30949 B16704.134;33069 B16704.103;33069 B16704.135;35636 B16704.104;39837 B16704.136;41459 B16704.107;41459 B16704.137;41905 B16704.108;39837 B16704.138;41459 B16704.111;41459 B16704.139;41905 B16704.112;45767 B16704.140;46033 B16704.115;46033 B16704.141;46192 B16704.116;44148 B16704.142;45061 B16704.119;45061 B16704.143;45106 B16704.120;45773 B16704.144;46039 B16704.123;46039 B16704.145;46198 B16704.124;45773 B16704.146;46039 B16704.127;46039 B16704.147;46198 B16704.128;47268 B16704.148;47292 B16704.131;47292 B16704.149;47307 B16704.132"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨6655, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14593 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-155919) 67108864, degreeTerms% "14593 1;14595 -1;30974 -1;33084 -2;35639 -1;39837 -2;41459 -4;41905 -2;44177 -1;45058 -2;45104 -1;45767 -2;46033 -4;46192 -2;45773 -1;46039 -2;46198 -1;47268 -1;47292 -2;47307 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14595 B16704.159;30974 B16704.160;33084 B16704.105;33084 B16704.152;35639 B16704.106;39837 B16704.136;41459 B16704.107;41459 B16704.137;41905 B16704.108;44177 B16704.161;45058 B16704.113;45058 B16704.154;45104 B16704.114;45767 B16704.140;46033 B16704.115;46033 B16704.141;46192 B16704.116;39837 B16704.170;41459 B16704.166;41459 B16704.171;41905 B16704.167;45773 B16704.144;46039 B16704.123;46039 B16704.145;46198 B16704.124;45767 B16704.163;46033 B16704.129;46033 B16704.158;46192 B16704.130;47268 B16704.148;47292 B16704.131;47292 B16704.149;47307 B16704.132"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows16816
end
